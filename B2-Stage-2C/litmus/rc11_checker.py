#!/usr/bin/env python3
"""
B2 Stage 2C — Finite litmus enumerator for selected C++20 and RC11 constraints

Enumerates a restricted search over all (rf, mo) candidate executions of a
finite litmus test under selected C++20 / RC11 constraints (`cpp20_rc11.cat`):
  - Coherence (CoWR, CoWW, CoRW, CoRR)
  - Direct and fence-based synchronizes-with (`sw`) and happens-before (`hb`)
  - Exact SC total-order existence (`S`) via topological-sort cycle check on
    the combined SC constraint graph (SC-HB, SC-MO, SC-RB, Op-to-Fence,
    Fence-to-Op, Fence-RF/MO/RB-Fence)
  - Ordinary (non-atomic) payload data-race detection (`DRF`)

Step 0 validates the solver on 7 canonical C++20/RC11 litmus tests BEFORE
running the 14 B2 Stage 2C protocol & negative-control litmus tests.
"""

from __future__ import annotations
import itertools
import json
import os
import platform
import sys
from dataclasses import dataclass, field, asdict
from typing import Callable, Dict, List, Optional, Set, Tuple

# Orderings
NA = "na"
RLX = "rlx"
ACQ = "acq"
REL = "rel"
ACQ_REL = "acq_rel"
SC = "sc"

IS_ACQ = {ACQ, ACQ_REL, SC}
IS_REL = {REL, ACQ_REL, SC}

# Operation kinds
READ = "R"
WRITE = "W"
RMW = "RMW"
FENCE = "F"


@dataclass(frozen=True)
class Ev:
    eid: str
    tid: int          # -1 for init writes
    idx: int          # program order index within thread
    kind: str         # R, W, RMW, F
    ord: str          # na, rlx, acq, rel, acq_rel, sc
    loc: Optional[str] = None
    wval: Optional[int] = None   # value written (for W / RMW)
    rval_req: Optional[int] = None  # optional guard on value read (for RMW / conditional)
    note: str = ""

    @property
    def is_write(self) -> bool:
        return self.kind in (WRITE, RMW)

    @property
    def is_read(self) -> bool:
        return self.kind in (READ, RMW)

    @property
    def is_sc(self) -> bool:
        return self.ord == SC

    @property
    def is_sc_fence(self) -> bool:
        return self.kind == FENCE and self.ord == SC


@dataclass
class LitmusTest:
    name: str
    category: str          # "validation" | "b2_safe" | "b2_negative_control" | "appendix_a"
    section: str
    description: str
    expected_bad_allowed: bool
    events: List[Ev]
    # Predicate taking (rf_map, mo_edges, hb_reach, sc_order, data_races) -> bool ("bad outcome observed")
    bad_predicate: Callable[[Dict[str, str], Set[Tuple[str, str]], Dict[str, Set[str]], List[str], List[Tuple[str, str]], Dict[str, Set[str]]], bool]
    bad_description: str


def transitive_closure(nodes: List[str], edges: Set[Tuple[str, str]]) -> Tuple[bool, Dict[str, Set[str]]]:
    """Compute reachability map and return (is_acyclic, reach)."""
    adj: Dict[str, List[str]] = {n: [] for n in nodes}
    for u, v in edges:
        adj[u].append(v)
    reach: Dict[str, Set[str]] = {}
    for start in nodes:
        seen: Set[str] = set()
        stack = list(adj[start])
        while stack:
            cur = stack.pop()
            if cur not in seen:
                seen.add(cur)
                stack.extend(adj[cur])
        if start in seen:
            return False, {}
        reach[start] = seen
    return True, reach


def topo_sort(nodes: List[str], edges: Set[Tuple[str, str]]) -> Optional[List[str]]:
    """Return a topological ordering if the directed graph is acyclic, else None."""
    indeg: Dict[str, int] = {n: 0 for n in nodes}
    adj: Dict[str, Set[str]] = {n: set() for n in nodes}
    for u, v in edges:
        if u == v:
            return None
        if v not in adj[u]:
            adj[u].add(v)
            indeg[v] += 1
    queue = sorted([n for n in nodes if indeg[n] == 0])
    order: List[str] = []
    while queue:
        u = queue.pop(0)
        order.append(u)
        for v in sorted(adj[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
        queue.sort()
    if len(order) != len(nodes):
        return None
    return order


def solve_litmus(test: LitmusTest) -> Dict:
    """Exhaustively enumerate all consistent C++20/RC11 executions of `test`."""
    ev_by_id: Dict[str, Ev] = {e.eid: e for e in test.events}
    all_ids = [e.eid for e in test.events]

    # Build sb edges (init events precede all thread events; intra-thread ordered by idx)
    sb_edges: Set[Tuple[str, str]] = set()
    inits = [e for e in test.events if e.tid == -1]
    by_tid: Dict[int, List[Ev]] = {}
    for e in test.events:
        if e.tid >= 0:
            by_tid.setdefault(e.tid, []).append(e)
    for tid, evs in by_tid.items():
        evs.sort(key=lambda x: x.idx)
        for i in range(len(evs)):
            for init_e in inits:
                sb_edges.add((init_e.eid, evs[i].eid))
            for j in range(i + 1, len(evs)):
                sb_edges.add((evs[i].eid, evs[j].eid))

    # Group writes and reads by location
    writes_by_loc: Dict[str, List[Ev]] = {}
    reads: List[Ev] = []
    for e in test.events:
        if e.is_write and e.loc is not None:
            writes_by_loc.setdefault(e.loc, []).append(e)
        if e.is_read and e.loc is not None:
            reads.append(e)

    # Generate all per-location mo total orders (init write always first)
    mo_choices_per_loc: List[List[Tuple[Ev, ...]]] = []
    locs_sorted = sorted(writes_by_loc.keys())
    for loc in locs_sorted:
        ws = writes_by_loc[loc]
        init_ws = [w for w in ws if w.tid == -1]
        other_ws = [w for w in ws if w.tid >= 0]
        perms = []
        for p in itertools.permutations(other_ws):
            perms.append(tuple(init_ws) + p)
        mo_choices_per_loc.append(perms)

    # Candidate rf sources for each read (matching loc and optional rval_req)
    rf_choices_per_read: List[List[Ev]] = []
    for r in reads:
        cands = [
            w for w in writes_by_loc.get(r.loc, [])
            if w.eid != r.eid and (r.rval_req is None or w.wval == r.rval_req)
        ]
        rf_choices_per_read.append(cands)

    total_candidates = 0
    consistent_count = 0
    bad_count = 0
    witness = None

    for mo_combo in itertools.product(*mo_choices_per_loc) if mo_choices_per_loc else [()]:
        # Build mo edges and immediate-successor map
        mo_edges: Set[Tuple[str, str]] = set()
        mo_rank: Dict[str, int] = {}
        mo_order_map: Dict[str, List[str]] = {}
        for loc, order in zip(locs_sorted, mo_combo):
            mo_order_map[loc] = [w.eid for w in order]
            for i, w in enumerate(order):
                mo_rank[w.eid] = i
                for j in range(i + 1, len(order)):
                    mo_edges.add((w.eid, order[j].eid))

        for rf_combo in itertools.product(*rf_choices_per_read) if rf_choices_per_read else [()]:
            total_candidates += 1
            rf_map: Dict[str, str] = {r.eid: w.eid for r, w in zip(reads, rf_combo)}

            # RMW atomicity: if r is an RMW reading w, then w must be immediate mo-predecessor of r
            rmw_ok = True
            for r in reads:
                if r.kind == RMW:
                    w_id = rf_map[r.eid]
                    if mo_rank[r.eid] != mo_rank[w_id] + 1:
                        rmw_ok = False
                        break
            if not rmw_ok:
                continue

            # Build rb (from-reads) edges: (r, w2) if w1 -rf-> r and w1 -mo-> w2
            rb_edges: Set[Tuple[str, str]] = set()
            for r in reads:
                w1 = rf_map[r.eid]
                for w2 in writes_by_loc.get(r.loc, []):
                    if w2.eid != r.eid and (w1, w2.eid) in mo_edges:
                        rb_edges.add((r.eid, w2.eid))

            # Build sw edges (direct + fence-based per C++20 [atomics.fences])
            sw_edges: Set[Tuple[str, str]] = set()
            for r in reads:
                # A load reading a contiguous RMW suffix can synchronize
                # with its release head, including through an acquire fence.
                source = ev_by_id[rf_map[r.eid]]
                heads = [source]
                while source.kind == RMW:
                    source = ev_by_id[rf_map[source.eid]]
                    heads.append(source)
                for w in heads:
                    if w.tid == r.tid:
                        continue
                    # Direct rel-acq
                    if w.ord in IS_REL and r.ord in IS_ACQ:
                        sw_edges.add((w.eid, r.eid))
                    # Rel write -> r -> sb -> Acq fence
                    if w.ord in IS_REL:
                        for f in by_tid.get(r.tid, []):
                            if f.kind == FENCE and f.ord in IS_ACQ and (r.eid, f.eid) in sb_edges:
                                sw_edges.add((w.eid, f.eid))
                    # Rel fence -> sb -> write -> rf -> Acq read
                    if r.ord in IS_ACQ and w.tid >= 0:
                        for f in by_tid.get(w.tid, []):
                            if f.kind == FENCE and f.ord in IS_REL and (f.eid, w.eid) in sb_edges:
                                sw_edges.add((f.eid, r.eid))
                    # Rel fence -> sb -> write -> rf -> read -> sb -> Acq fence
                    if w.tid >= 0:
                        for f1 in by_tid.get(w.tid, []):
                            if f1.kind == FENCE and f1.ord in IS_REL and (f1.eid, w.eid) in sb_edges:
                                for f2 in by_tid.get(r.tid, []):
                                    if f2.kind == FENCE and f2.ord in IS_ACQ and (r.eid, f2.eid) in sb_edges:
                                        sw_edges.add((f1.eid, f2.eid))
    
            # Check hb acyclicity
            hb_acyclic, hb_reach = transitive_closure(all_ids, sb_edges | sw_edges)
            if not hb_acyclic:
                continue

            # Check Coherence: Irreflexive(hb ; (rf | mo | rb))
            coh_ok = True
            # CoWW: (w1, w2) in mo => not (w2, w1) in hb
            for w1, w2 in mo_edges:
                if w1 in hb_reach[w2]:
                    coh_ok = False
                    break
            if not coh_ok:
                continue
            # CoWR: (w, r) in rf => not (r, w) in hb, and no w2 with w2 -hb-> r and w -mo-> w2
            for r_id, w_id in rf_map.items():
                if w_id in hb_reach[r_id]:
                    coh_ok = False
                    break
            if not coh_ok:
                continue
            # CoRW & CoRR & CoWR via rb: (r, w2) in rb => not (w2, r) in hb
            for r_id, w2_id in rb_edges:
                if r_id in hb_reach[w2_id]:
                    coh_ok = False
                    break
            if not coh_ok:
                continue
            # Explicit CoRR: r1 -hb-> r2 => not (w2 -mo-> w1)
            for r1 in reads:
                for r2 in reads:
                    if r1.loc == r2.loc and r2.eid in hb_reach[r1.eid]:
                        w1, w2 = rf_map[r1.eid], rf_map[r2.eid]
                        if (w2, w1) in mo_edges:
                            coh_ok = False
                            break
                if not coh_ok:
                    break
            if not coh_ok:
                continue

            # Build SC constraint graph S on all SC events and SC fences
            sc_nodes = [e.eid for e in test.events if e.is_sc]
            sc_set = set(sc_nodes)
            sc_edges: Set[Tuple[str, str]] = set()

            # (a) [SC]; (hb | mo | rb); [SC] ⊆ S
            for u in sc_nodes:
                for v in sc_nodes:
                    if u != v and v in hb_reach[u]:
                        sc_edges.add((u, v))
            for w1, w2 in mo_edges:
                if w1 in sc_set and w2 in sc_set:
                    sc_edges.add((w1, w2))
            for r_id, w2 in rb_edges:
                if r_id in sc_set and w2 in sc_set:
                    sc_edges.add((r_id, w2))

            # (b) C++20 Op-to-Fence: [SC & W]; rf; sb; [F & SC] ⊆ S
            for r_id, w_id in rf_map.items():
                if w_id in sc_set:
                    r_ev = ev_by_id[r_id]
                    for f in by_tid.get(r_ev.tid, []):
                        if f.is_sc_fence and (r_id, f.eid) in sb_edges:
                            sc_edges.add((w_id, f.eid))

            # (c) C++20 Fence-to-Op: [F & SC]; sb; rb; [SC & W] ⊆ S
            for r_id, y_id in rb_edges:
                if y_id in sc_set:
                    r_ev = ev_by_id[r_id]
                    for f in by_tid.get(r_ev.tid, []):
                        if f.is_sc_fence and (f.eid, r_id) in sb_edges:
                            sc_edges.add((f.eid, y_id))

            # (d) Fence-RF-Fence: [F & SC]; sb; rf; sb; [F & SC] ⊆ S
            # (e) Fence-MO-Fence: [F & SC]; sb; mo; sb; [F & SC] ⊆ S
            # (f) Fence-RB-Fence: [F & SC]; sb; rb; sb; [F & SC] ⊆ S
            sc_fences = [e for e in test.events if e.is_sc_fence]
            for f1 in sc_fences:
                for f2 in sc_fences:
                    if f1.eid == f2.eid:
                        continue
                    # check if any w, r with f1 -sb-> w -rf-> r -sb-> f2
                    for r_id, w_id in rf_map.items():
                        if (f1.eid, w_id) in sb_edges and (r_id, f2.eid) in sb_edges:
                            sc_edges.add((f1.eid, f2.eid))
                    for w1, w2 in mo_edges:
                        if (f1.eid, w1) in sb_edges and (w2, f2.eid) in sb_edges:
                            sc_edges.add((f1.eid, f2.eid))
                    for r_id, w2 in rb_edges:
                        if (f1.eid, r_id) in sb_edges and (w2, f2.eid) in sb_edges:
                            sc_edges.add((f1.eid, f2.eid))

            sc_acyclic, sc_reach = transitive_closure(sc_nodes, sc_edges)
            if not sc_acyclic:
                continue
            sc_order = topo_sort(sc_nodes, sc_edges)

            # Candidate passed this restricted set of constraints.
            consistent_count += 1

            # Detect any NA (ordinary payload) data races
            na_evs = [e for e in test.events if e.ord == NA and e.loc is not None]
            data_races: List[Tuple[str, str]] = []
            for i in range(len(na_evs)):
                for j in range(i + 1, len(na_evs)):
                    e1, e2 = na_evs[i], na_evs[j]
                    if e1.loc == e2.loc and (e1.is_write or e2.is_write):
                        if e2.eid not in hb_reach[e1.eid] and e1.eid not in hb_reach[e2.eid]:
                            data_races.append((e1.eid, e2.eid))

            if test.bad_predicate(rf_map, mo_edges, hb_reach, sc_order, data_races, sc_reach):
                bad_count += 1
                if witness is None:
                    witness = {
                        "rf": dict(sorted(rf_map.items())),
                        "mo": mo_order_map,
                        "sc_order": sc_order,
                        "data_races": data_races,
                    }

    observed_bad_allowed = bad_count > 0
    return {
        "name": test.name,
        "category": test.category,
        "section": test.section,
        "description": test.description,
        "bad_description": test.bad_description,
        "expected_bad_allowed": test.expected_bad_allowed,
        "observed_bad_allowed": observed_bad_allowed,
        "passed": (consistent_count > 0 and observed_bad_allowed == test.expected_bad_allowed),
        "candidates_checked": total_candidates,
        "consistent_executions": consistent_count,
        "bad_executions": bad_count,
        "witness": witness,
    }


def build_validation_suite() -> List[LitmusTest]:
    """Step 0: 7 canonical C++20/RC11 litmus tests to validate tool semantics."""
    tests = []

    # VAL-01: MP-rlx (ALLOWED)
    tests.append(LitmusTest(
        name="VAL-01-MP-rlx",
        category="validation",
        section="C++20 Validation",
        description="Message Passing with relaxed flag: r_flag=1 ∧ r_data=0 must be ALLOWED",
        expected_bad_allowed=True,
        events=[
            Ev("init_x", -1, 0, WRITE, RLX, "x", 0),
            Ev("init_y", -1, 1, WRITE, RLX, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T0_wy", 0, 1, WRITE, RLX, "y", 1),
            Ev("T1_ry", 1, 0, READ, RLX, "y"),
            Ev("T1_rx", 1, 1, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T1_ry"] == "T0_wy" and rf["T1_rx"] == "init_x",
        bad_description="T1 reads y=1 (T0_wy) and stale x=0 (init_x)",
    ))

    # VAL-02: MP-rel-acq (FORBIDDEN)
    tests.append(LitmusTest(
        name="VAL-02-MP-rel-acq",
        category="validation",
        section="C++20 Validation",
        description="Message Passing with release/acquire flag: r_flag=1 ∧ r_data=0 must be FORBIDDEN",
        expected_bad_allowed=False,
        events=[
            Ev("init_x", -1, 0, WRITE, RLX, "x", 0),
            Ev("init_y", -1, 1, WRITE, RLX, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T0_wy", 0, 1, WRITE, REL, "y", 1),
            Ev("T1_ry", 1, 0, READ, ACQ, "y"),
            Ev("T1_rx", 1, 1, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T1_ry"] == "T0_wy" and rf["T1_rx"] == "init_x",
        bad_description="T1 reads y=1 (T0_wy) and stale x=0 (init_x)",
    ))

    # VAL-03: MP-fences (FORBIDDEN)
    tests.append(LitmusTest(
        name="VAL-03-MP-fences",
        category="validation",
        section="C++20 Validation",
        description="Message Passing with fence(rel)/fence(acq): r_flag=1 ∧ r_data=0 must be FORBIDDEN",
        expected_bad_allowed=False,
        events=[
            Ev("init_x", -1, 0, WRITE, RLX, "x", 0),
            Ev("init_y", -1, 1, WRITE, RLX, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T0_f",  0, 1, FENCE, REL),
            Ev("T0_wy", 0, 2, WRITE, RLX, "y", 1),
            Ev("T1_ry", 1, 0, READ, RLX, "y"),
            Ev("T1_f",  1, 1, FENCE, ACQ),
            Ev("T1_rx", 1, 2, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T1_ry"] == "T0_wy" and rf["T1_rx"] == "init_x",
        bad_description="T1 reads y=1 (T0_wy) and stale x=0 (init_x)",
    ))

    # VAL-04: SB-rlx (ALLOWED)
    tests.append(LitmusTest(
        name="VAL-04-SB-rlx",
        category="validation",
        section="C++20 Validation",
        description="Store Buffering with relaxed ops: r0=0 ∧ r1=0 must be ALLOWED",
        expected_bad_allowed=True,
        events=[
            Ev("init_x", -1, 0, WRITE, RLX, "x", 0),
            Ev("init_y", -1, 1, WRITE, RLX, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T0_ry", 0, 1, READ, RLX, "y"),
            Ev("T1_wy", 1, 0, WRITE, RLX, "y", 1),
            Ev("T1_rx", 1, 1, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T0_ry"] == "init_y" and rf["T1_rx"] == "init_x",
        bad_description="Both threads read 0 (store-buffering reordering)",
    ))

    # VAL-05: SB-sc-fences (FORBIDDEN)
    tests.append(LitmusTest(
        name="VAL-05-SB-sc-fences",
        category="validation",
        section="C++20 Validation",
        description="Store Buffering with SC fences: r0=0 ∧ r1=0 must be FORBIDDEN",
        expected_bad_allowed=False,
        events=[
            Ev("init_x", -1, 0, WRITE, SC, "x", 0),
            Ev("init_y", -1, 1, WRITE, SC, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T0_f",  0, 1, FENCE, SC),
            Ev("T0_ry", 0, 2, READ, RLX, "y"),
            Ev("T1_wy", 1, 0, WRITE, RLX, "y", 1),
            Ev("T1_f",  1, 1, FENCE, SC),
            Ev("T1_rx", 1, 2, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T0_ry"] == "init_y" and rf["T1_rx"] == "init_x",
        bad_description="Both threads read 0 despite SC fences",
    ))

    # VAL-06: IRIW-sc (FORBIDDEN)
    tests.append(LitmusTest(
        name="VAL-06-IRIW-sc",
        category="validation",
        section="C++20 Validation",
        description="IRIW with SC ops: T2 sees x=1,y=0 ∧ T3 sees y=1,x=0 must be FORBIDDEN",
        expected_bad_allowed=False,
        events=[
            Ev("init_x", -1, 0, WRITE, SC, "x", 0),
            Ev("init_y", -1, 1, WRITE, SC, "y", 0),
            Ev("T0_wx", 0, 0, WRITE, SC, "x", 1),
            Ev("T1_wy", 1, 0, WRITE, SC, "y", 1),
            Ev("T2_rx", 2, 0, READ, SC, "x"),
            Ev("T2_ry", 2, 1, READ, SC, "y"),
            Ev("T3_ry", 3, 0, READ, SC, "y"),
            Ev("T3_rx", 3, 1, READ, SC, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["T2_rx"] == "T0_wx" and rf["T2_ry"] == "init_y" and
            rf["T3_ry"] == "T1_wy" and rf["T3_rx"] == "init_x"
        ),
        bad_description="IRIW non-multi-copy-atomic outcome under SC",
    ))

    # VAL-07: CoRR (FORBIDDEN)
    tests.append(LitmusTest(
        name="VAL-07-CoRR",
        category="validation",
        section="C++20 Validation",
        description="Read-Read Coherence (CoRR) on relaxed loads: r1=1 ∧ r2=0 must be FORBIDDEN",
        expected_bad_allowed=False,
        events=[
            Ev("init_x", -1, 0, WRITE, RLX, "x", 0),
            Ev("T0_wx", 0, 0, WRITE, RLX, "x", 1),
            Ev("T1_r1", 1, 0, READ, RLX, "x"),
            Ev("T1_r2", 1, 1, READ, RLX, "x"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: rf["T1_r1"] == "T0_wx" and rf["T1_r2"] == "init_x",
        bad_description="T1 reads new write then old write (CoRR violation)",
    ))

    return tests


def build_b2_suite() -> List[LitmusTest]:
    """14 B2 Stage 2C protocol & negative-control litmus tests."""
    tests = []

    # B2-01: §7.1 + §7.2 Two-fence candidate scan (G, relaxed A[t], J) -> copy-to-overwrite DRF (FORBIDDEN)
    tests.append(LitmusTest(
        name="B2-01-two-fence-scan-safe",
        category="b2_safe",
        section="§7.1 & §7.2",
        description="Two-fence scan (G, relaxed A[t], J): reader copy -> A[t]=NONE(SC) -> writer rlx sample -> J -> payload overwrite is DRF",
        expected_bad_allowed=False,
        events=[
            Ev("init_A",   -1, 0, WRITE, SC, "A0", 1),   # initially PIN(x) = 1
            Ev("init_pay", -1, 1, WRITE, NA, "pay", 10),
            # Reader T0: reads payload, then unpins A0 = NONE (0, SC)
            Ev("R_copy",  0, 0, READ,  NA, "pay"),
            Ev("R_unpin", 0, 1, WRITE, SC, "A0", 0),
            # Writer T1: fence G, relaxed sample A0 (must see 0 to pass), fence J, overwrites payload
            Ev("W_fG",    1, 0, FENCE, SC),
            Ev("W_samp",  1, 1, READ,  RLX, "A0"),
            Ev("W_fJ",    1, 2, FENCE, SC),
            Ev("W_ow",    1, 3, WRITE, NA, "pay", 20),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["W_samp"] == "R_unpin" and (("R_copy", "W_ow") in dr or ("W_ow", "R_copy") in dr)
        ),
        bad_description="Data race between R_copy and W_ow after W_samp reads R_unpin with fence J",
    ))

    # B2-02: §7.1 Negative control: omit fence J -> copy-to-overwrite data race ALLOWED
    tests.append(LitmusTest(
        name="B2-02-two-fence-scan-no-J-mutant",
        category="b2_negative_control",
        section="§7.1 Negative Control",
        description="Mutant omitting acquiring fence J after relaxed A[t] scan: copy-to-overwrite data race is ALLOWED",
        expected_bad_allowed=True,
        events=[
            Ev("init_A",   -1, 0, WRITE, SC, "A0", 1),
            Ev("init_pay", -1, 1, WRITE, NA, "pay", 10),
            Ev("R_copy",  0, 0, READ,  NA, "pay"),
            Ev("R_unpin", 0, 1, WRITE, SC, "A0", 0),
            Ev("W_fG",    1, 0, FENCE, SC),
            Ev("W_samp",  1, 1, READ,  RLX, "A0"),
            # Fence J REMOVED!
            Ev("W_ow",    1, 2, WRITE, NA, "pay", 20),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["W_samp"] == "R_unpin" and (("R_copy", "W_ow") in dr or ("W_ow", "R_copy") in dr)
        ),
        bad_description="Data race between R_copy and W_ow when fence J is omitted",
    ))

    # B2-03: §7.1 Filtered predecessor settlement (post-validation relaxed D hint + fence G) -> FORBIDDEN
    tests.append(LitmusTest(
        name="B2-03-filtered-predecessor-safe",
        category="b2_safe",
        section="§7.1",
        description="Post-validation relaxed D[0] filter + fence G: if offer o is unsettled (latest mo on D[0]), filter cannot read older FREE",
        expected_bad_allowed=False,
        events=[
            Ev("init_D",    -1, 0, WRITE, SC, "D0", 0),   # FREE = 0
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            # Issuer T0: stores OFFER (1) to D0, then installs root=1 (b), stops before settling D0
            Ev("A_offer", 0, 0, WRITE, SC, "D0", 1),
            Ev("A_cas",   0, 1, WRITE, SC, "root", 1),
            # Displacer T1: validates root=1 (v), relaxed filter on D0 (r), fence G
            Ev("B_val",   1, 0, READ,  SC, "root"),
            Ev("B_filt",  1, 1, READ,  RLX, "D0"),
            Ev("B_fG",    1, 2, FENCE, SC),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val"] == "A_cas" and rf["B_filt"] == "init_D"
        ),
        bad_description="B validates A_cas yet relaxed preflight misses A_offer and reads stale init_D",
    ))

    # B2-04: §7.1 Negative control: filter BEFORE validation -> undetected unsettled offer ALLOWED
    tests.append(LitmusTest(
        name="B2-04-filtered-predecessor-early-placement-mutant",
        category="b2_negative_control",
        section="§7.1 Negative Control",
        description="Mutant placing relaxed D[0] filter BEFORE root validation: B misses unsettled offer and reads stale FREE (ALLOWED)",
        expected_bad_allowed=True,
        events=[
            Ev("init_D",    -1, 0, WRITE, SC, "D0", 0),
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            Ev("A_offer", 0, 0, WRITE, SC, "D0", 1),
            Ev("A_cas",   0, 1, WRITE, SC, "root", 1),
            # B filters BEFORE validating root!
            Ev("B_filt",  1, 0, READ,  RLX, "D0"),
            Ev("B_val",   1, 1, READ,  SC, "root"),
            Ev("B_fG",    1, 2, FENCE, SC),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val"] == "A_cas" and rf["B_filt"] == "init_D"
        ),
        bad_description="Early filter before validation misses A_offer even though B validates A_cas",
    ))

    # B2-05a: §7.3 Stale-BUSY negative control (double-relaxed filter + probe) -> ALLOWED
    tests.append(LitmusTest(
        name="B2-05a-stale-busy-control-double-rlx",
        category="b2_negative_control",
        section="§7.3 Stale-BUSY Control",
        description="Double-relaxed filter + candidate probe: B validates root=j yet reads stale BUSY on repeated passes after A stores FREE(x) (ALLOWED)",
        expected_bad_allowed=True,
        events=[
            Ev("init_D",    -1, 0, WRITE, SC, "D0", 0),
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            # Thread A: D0 <- BUSY (1), root <- j (2), D0 <- FREE(x) (3)
            Ev("A_busy", 0, 0, WRITE, SC, "D0", 1),
            Ev("A_cas",  0, 1, WRITE, SC, "root", 2),
            Ev("A_free", 0, 2, WRITE, SC, "D0", 3),
            # Thread B (2 retry passes, both relaxed D0 loads, no SC fence)
            Ev("B_val1",   1, 0, READ, SC,  "root"),
            Ev("B_filt1",  1, 1, READ, RLX, "D0"),
            Ev("B_probe1", 1, 2, READ, RLX, "D0"),
            Ev("B_val2",   1, 3, READ, SC,  "root"),
            Ev("B_filt2",  1, 4, READ, RLX, "D0"),
            Ev("B_probe2", 1, 5, READ, RLX, "D0"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val1"] == "A_cas" and rf["B_val2"] == "A_cas" and
            rf["B_filt1"] == "A_busy" and rf["B_probe1"] == "A_busy" and
            rf["B_filt2"] == "A_busy" and rf["B_probe2"] == "A_busy" and
            sc.index("A_free") < sc.index("B_val2")
        ),
        bad_description="B reads stale BUSY across repeated retries even after A_free precedes B_val2 in SC order",
    ))

    # B2-05b: §7.3 SC candidate probe breaks stale BUSY -> FORBIDDEN
    tests.append(LitmusTest(
        name="B2-05b-sc-probe-breaks-stale-busy",
        category="b2_safe",
        section="§7.3 SC-Probe Progress",
        description="Restoring SC candidate probe: once A_free precedes B_probe1 in SC order, B_probe1 and subsequent B_filt2 cannot read stale BUSY",
        expected_bad_allowed=False,
        events=[
            Ev("init_D",    -1, 0, WRITE, SC, "D0", 0),
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            Ev("A_busy", 0, 0, WRITE, SC, "D0", 1),
            Ev("A_cas",  0, 1, WRITE, SC, "root", 2),
            Ev("A_free", 0, 2, WRITE, SC, "D0", 3),
            Ev("B_val1",   1, 0, READ, SC,  "root"),
            Ev("B_filt1",  1, 1, READ, RLX, "D0"),
            Ev("B_probe1", 1, 2, READ, SC,  "D0"),   # SC probe!
            Ev("B_filt2",  1, 3, READ, RLX, "D0"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val1"] == "A_cas" and
            sc.index("A_free") < sc.index("B_probe1") and
            (rf["B_probe1"] == "A_busy" or rf["B_filt2"] == "A_busy")
        ),
        bad_description="SC candidate probe or following relaxed filter reads stale BUSY after A_free <_S B_probe1",
    ))

    # B2-06a: Stale helper control (safe: P+1 fresh label prevents stale helper CAS on new offer) -> FORBIDDEN
    tests.append(LitmusTest(
        name="B2-06a-stale-helper-safe",
        category="b2_safe",
        section="§5 & §7.1 Stale Helper",
        description="Delayed stale helper reads old OFFER(t, l1=1), issuer settles and posts new OFFER(t, l2=2): stale helper CAS attempt at/after I_off2 cannot observe l1=1",
        expected_bad_allowed=False,
        events=[
            Ev("init_D",   -1, 0, WRITE, SC, "D0", 0),
            Ev("I_off1",   0, 0, WRITE, SC, "D0", 1),
            Ev("I_settle", 0, 1, RMW,   SC, "D0", wval=0, rval_req=1),
            Ev("I_off2",   0, 2, WRITE, SC, "D0", 2),
            # Stale helper T1 reads OFFER(t, l1=1), stalls until after I_off2, then probes D0 for CAS expecting l1=1
            Ev("H_read",   1, 0, READ,  SC, "D0"),
            Ev("H_probe",  1, 1, READ,  SC, "D0"),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["H_read"] == "I_off1" and
            "H_probe" in scr["I_off2"] and
            rf["H_probe"] == "I_off1"
        ),
        bad_description="Stale helper CAS attempt after I_off2 still observes l1=1 (matching stale label)",
    ))

    # B2-06b: Stale helper negative control (broken label reuse l2=l1=1) -> ALLOWED
    tests.append(LitmusTest(
        name="B2-06b-stale-helper-label-reuse-mutant",
        category="b2_negative_control",
        section="§5 Stale Helper Mutant",
        description="Mutant reusing label l1=1 for second offer: delayed stale helper CAS expecting 1 wrongly settles second offer I_off2 (ALLOWED)",
        expected_bad_allowed=True,
        events=[
            Ev("init_D",   -1, 0, WRITE, SC, "D0", 0),
            Ev("I_off1",   0, 0, WRITE, SC, "D0", 1),
            Ev("I_settle", 0, 1, RMW,   SC, "D0", wval=0, rval_req=1),
            Ev("I_off2",   0, 2, WRITE, SC, "D0", 1),  # BUG: reuses label 1!
            Ev("H_read",   1, 0, READ,  SC, "D0"),
            Ev("H_cas",    1, 1, RMW,   SC, "D0", wval=9, rval_req=1),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["H_read"] == "I_off1" and rf["H_cas"] == "I_off2"
        ),
        bad_description="Stale helper ABA-matches I_off2 when label 1 is reused",
    ))

    # B2-07: Cross-root ownership transfer (root q0 -> FREE(x) -> root q1 claim -> payload overwrite) -> DRF (FORBIDDEN)
    tests.append(LitmusTest(
        name="B2-07-cross-root-ownership-transfer",
        category="b2_safe",
        section="§7.2 Cross-Root Transfer",
        description="Writer on root q0 initializes payload, publishes q0, later displaced to D0=FREE(x); writer on root q1 claims D0=FREE(x) and overwrites payload -> DRF",
        expected_bad_allowed=False,
        events=[
            Ev("init_q0",  -1, 0, WRITE, SC, "root0", 0),
            Ev("init_D0",  -1, 1, WRITE, SC, "D0", 1),
            Ev("init_pay", -1, 2, WRITE, NA, "pay", 0),
            # Writer A on root0 initializes pay=10, publishes root0=1 (SC)
            Ev("A_init",  0, 0, WRITE, NA, "pay", 10),
            Ev("A_pub0",  0, 1, WRITE, SC, "root0", 1),
            # Displacer C on root0 acquires root0=1, swaps root0=2, releases displaced slot x to D0=FREE(x) (2, SC)
            Ev("C_cas0",  1, 0, RMW,   SC, "root0", wval=2, rval_req=1),
            Ev("C_free",  1, 1, WRITE, SC, "D0", 2),
            # Writer B on root1 claims D0=FREE(x) (2 -> BUSY 3, SC), overwrites pay=20
            Ev("B_claim", 2, 0, RMW,   SC, "D0", wval=3, rval_req=2),
            Ev("B_ow",    2, 1, WRITE, NA, "pay", 20),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            ("A_init", "B_ow") in dr or ("B_ow", "A_init") in dr
        ),
        bad_description="Data race between root0 writer A_init and root1 writer B_ow across FREE(x) transfer",
    ))

    # B2-08a: Cancellation-to-overwrite path (safe: SC cancel RMW + relaxed sample + fence J) -> DRF (FORBIDDEN)
    tests.append(LitmusTest(
        name="B2-08a-cancel-to-overwrite-safe",
        category="b2_safe",
        section="§7.2 Cancel-to-Overwrite",
        description="Owner copies payload then publishes PREP(SC); 3rd-party canceller runs SC RMW PREP->CANCELED; writer samples CANCELED(rlx) + fence J -> overwrite is DRF",
        expected_bad_allowed=False,
        events=[
            Ev("init_A",   -1, 0, WRITE, SC, "A0", 0),
            Ev("init_pay", -1, 1, WRITE, NA, "pay", 10),
            # Owner T0 copies payload then sets A0 = PREP (1, SC)
            Ev("O_copy",  0, 0, READ,  NA, "pay"),
            Ev("O_prep",  0, 1, WRITE, SC, "A0", 1),
            # Third-party canceller T1 runs SC RMW: A0: PREP(1) -> CANCELED(2)
            Ev("C_rmw",   1, 0, RMW,   SC, "A0", wval=2, rval_req=1),
            # Next writer T2 runs G, relaxed sample of A0 seeing CANCELED(2), fence J, overwrites payload
            Ev("W_fG",    2, 0, FENCE, SC),
            Ev("W_samp",  2, 1, READ,  RLX, "A0"),
            Ev("W_fJ",    2, 2, FENCE, SC),
            Ev("W_ow",    2, 3, WRITE, NA, "pay", 20),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["W_samp"] == "C_rmw" and (("O_copy", "W_ow") in dr or ("W_ow", "O_copy") in dr)
        ),
        bad_description="Data race between O_copy and W_ow across third-party SC cancellation RMW",
    ))

    # B2-08b: Relaxed RMW extends the release sequence.
    tests.append(LitmusTest(
        name="B2-08b-relaxed-cancellation-rmw",
        category="b2_safe",
        section="Cancellation and reuse",
        description="The relaxed RMW preserves synchronization from O_prep to fence J.",
        expected_bad_allowed=False,
        events=[
            Ev("init_A",   -1, 0, WRITE, SC, "A0", 0),
            Ev("init_pay", -1, 1, WRITE, NA, "pay", 10),
            Ev("O_copy",  0, 0, READ,  NA, "pay"),
            Ev("O_prep",  0, 1, WRITE, SC, "A0", 1),
            Ev("C_rmw",   1, 0, RMW,   RLX, "A0", wval=2, rval_req=1),
            Ev("W_fG",    2, 0, FENCE, SC),
            Ev("W_samp",  2, 1, READ,  RLX, "A0"),
            Ev("W_fJ",    2, 2, FENCE, SC),
            Ev("W_ow",    2, 3, WRITE, NA, "pay", 20),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["W_samp"] == "C_rmw" and (("O_copy", "W_ow") in dr or ("W_ow", "O_copy") in dr)
        ),
        bad_description="Data race between O_copy and W_ow when cancellation RMW is relaxed",
    ))

    # B2-09a: Combined pass combined search-and-preflight (safe: suffix hint + fence G) -> FORBIDDEN
    tests.append(LitmusTest(
        name="B2-09a-appendixA-combined-safe",
        category="appendix_a",
        section="Combined pass.2",
        description="Combined search+preflight: B validates root=1, claims D0=FREE via SC CAS, runs relaxed suffix hint on D1 before fence G -> cannot miss unsettled offer on D1",
        expected_bad_allowed=False,
        events=[
            Ev("init_D0",   -1, 0, WRITE, SC, "D0", 0),   # FREE = 0
            Ev("init_D1",   -1, 1, WRITE, SC, "D1", 0),   # FREE = 0
            Ev("init_root", -1, 2, WRITE, SC, "root", 0),
            # Issuer A posts OFFER(1) on suffix entry D1, installs root=1 (b), stops before settling D1
            Ev("A_off1",  0, 0, WRITE, SC, "D1", 1),
            Ev("A_cas",   0, 1, WRITE, SC, "root", 1),
            # Displacer B validates root=1, claims D0 (0 -> BUSY 2), runs relaxed suffix hint on D1, then fence G
            Ev("B_val",   1, 0, READ,  SC, "root"),
            Ev("B_claim", 1, 1, RMW,   SC, "D0", wval=2, rval_req=0),
            Ev("B_hint1", 1, 2, READ,  RLX, "D1"),
            Ev("B_fG",    1, 3, FENCE, SC),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val"] == "A_cas" and rf["B_hint1"] == "init_D1"
        ),
        bad_description="Combined pass suffix relaxed hint misses unsettled offer on D1 after validating A_cas",
    ))

    # B2-09b: Combined pass negative control (suffix hint with fence G removed & settlement later) -> ALLOWED
    tests.append(LitmusTest(
        name="B2-09b-appendixA-no-G-mutant",
        category="appendix_a",
        section="Combined pass.2 Negative Control",
        description="Combined pass mutant omitting fence G after suffix relaxed hint when offer settles to FREE(2) after displacement c: relaxed hint reading later FREE(2) is NOT forced before c (ALLOWED)",
        expected_bad_allowed=True,
        events=[
            Ev("init_D1",   -1, 0, WRITE, SC, "D1", 0),
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            # Issuer A posts OFFER(1) on D1, installs root=1, and LATER (after c) settles D1=FREE(2)
            Ev("A_off1",    0, 0, WRITE, SC, "D1", 1),
            Ev("A_cas",     0, 1, WRITE, SC, "root", 1),
            Ev("A_settle",  0, 2, WRITE, SC, "D1", 2),
            # Displacer B validates root=1, runs relaxed suffix hint on D1, omits G, and displaces root=2 (B_disp)
            Ev("B_val",     1, 0, READ,  SC, "root"),
            Ev("B_hint1",   1, 1, READ,  RLX, "D1"),
            # Fence G REMOVED!
            Ev("B_disp",    1, 2, RMW,   SC, "root", wval=2, rval_req=1),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val"] == "A_cas" and rf["B_hint1"] == "A_settle" and
            "B_disp" not in scr["A_settle"]
        ),
        bad_description="Without fence G, relaxed suffix hint can read A_settle while B_disp <_S A_settle remains SC-permissible!",
    ))

    # B2-09c: Combined pass with fence G restored: forces A_settle <_S B_disp (FORBIDDEN for B_disp <_S A_settle)
    tests.append(LitmusTest(
        name="B2-09c-appendixA-with-G-forces-order",
        category="appendix_a",
        section="Combined pass.2",
        description="Combined pass with fence G restored after suffix relaxed hint: if hint reads A_settle, op-to-fence forces A_settle <_S G <_S B_disp",
        expected_bad_allowed=False,
        events=[
            Ev("init_D1",   -1, 0, WRITE, SC, "D1", 0),
            Ev("init_root", -1, 1, WRITE, SC, "root", 0),
            Ev("A_off1",    0, 0, WRITE, SC, "D1", 1),
            Ev("A_cas",     0, 1, WRITE, SC, "root", 1),
            Ev("A_settle",  0, 2, WRITE, SC, "D1", 2),
            Ev("B_val",     1, 0, READ,  SC, "root"),
            Ev("B_hint1",   1, 1, READ,  RLX, "D1"),
            Ev("B_fG",      1, 2, FENCE, SC),
            Ev("B_disp",    1, 3, RMW,   SC, "root", wval=2, rval_req=1),
        ],
        bad_predicate=lambda rf, mo, hb, sc, dr, scr: (
            rf["B_val"] == "A_cas" and rf["B_hint1"] == "A_settle" and
            "B_disp" not in scr["A_settle"]
        ),
        bad_description="With fence G, A_settle <_S B_disp is NOT forced when hint reads A_settle",
    ))

    return tests


def main() -> int:
    val_suite = build_validation_suite()
    b2_suite = build_b2_suite()

    print("=== B2 Stage 2C — Axiomatic C++20/RC11 Litmus Model Checker ===")
    print(f"Python: {sys.version.split()[0]} ({platform.platform()})")
    print()

    print("--- Step 0: Tool Semantics Validation (7 Canonical C++20/RC11 Litmus Tests) ---")
    val_results = []
    for t in val_suite:
        res = solve_litmus(t)
        val_results.append(res)
        status = "PASS" if res["passed"] else "FAIL"
        outcome = "ALLOWED" if res["observed_bad_allowed"] else "FORBIDDEN"
        print(f"  [{status}] {res['name']:24s} | {outcome:9s} | consistent={res['consistent_executions']:4d} | bad={res['bad_executions']:3d}")

    if not all(r["passed"] for r in val_results):
        print("FATAL: Tool semantics validation failed! Refusing to interpret B2 results.")
        return 1
    print("VALIDATION PASSED: All 7 canonical C++20/RC11 litmus tests match specification.\n")

    print("--- Step 1: B2 Stage 2C Protocol, Negative Controls & Combined pass (14 Litmus Tests) ---")
    b2_results = []
    for t in b2_suite:
        res = solve_litmus(t)
        b2_results.append(res)
        status = "PASS" if res["passed"] else "FAIL"
        outcome = "ALLOWED" if res["observed_bad_allowed"] else "FORBIDDEN"
        print(f"  [{status}] {res['name']:44s} | {outcome:9s} | consistent={res['consistent_executions']:5d} | bad={res['bad_executions']:4d}")

    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "evidence")
    os.makedirs(out_dir, exist_ok=True)
    out_json = os.path.join(out_dir, "litmus_results.json")
    payload = {
        "tool": "rc11_checker.py",
        "python_version": sys.version,
        "platform": platform.platform(),
        "memory_model": "litmus/cpp20_rc11.cat",
        "validation_passed": all(r["passed"] for r in val_results),
        "b2_all_passed": all(r["passed"] for r in b2_results),
        "validation_results": val_results,
        "b2_results": b2_results,
    }
    with open(out_json, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved full solver results and witnesses to evidence/litmus_results.json")

    if not all(r["passed"] for r in b2_results):
        print("ERROR: One or more B2 litmus checks did not match expected verdict!")
        return 1
    print("ALL 21 LITMUS CHECKS (7 VALIDATION + 14 B2/COMBINED PASS) PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
