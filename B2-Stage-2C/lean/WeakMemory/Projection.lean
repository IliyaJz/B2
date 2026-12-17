import WeakMemory.Model

/-!
# B2 Stage 2C — Weak-Memory Proofs (§7, §7.3 Negative Control, Combined pass)

Mechanizes the weak-memory arguments of **Section 7**
on top of the C++20/RC11 axiomatic model in `WeakMemory.Model`:

1. **§7.1 Two-Fence Candidate Scans** (`two_fence_scan_bounds`, `two_fence_cut_consistent`)
2. **§7.1 Filtered Predecessor Settlement** (`filtered_predecessor_settled`)
3. **§7.2 Genuine Happens-Before for Ordinary Payloads**:
   - `init_to_copy_hb`
   - `writer_to_writer_cross_root_hb` & `writer_chain_hb`
   - `copy_to_overwrite_hb`
   - `cancel_to_overwrite_hb`
4. **§7.3 Streaming Progress under `FP_SC`**:
   - `stable_record_fence_cutoff`
   - `sc_probe_breaks_stale_offer`
5. **§7.3 Negative Control (`stale_busy_counterexample_consistent`)**:
   Explicit machine-checked infinite execution proving that relaxing BOTH the filter
   and candidate probe permits thread B to read stale `BUSY` forever while satisfying
   every axiom of `ConsistentExec` AND `FP_SC`.
6. **Combined pass Independent Evaluation** (`appendixA_combined_safety`, `appendixA_obs_count`).
-/

namespace B2.WeakMemory

/-! ## §7.1 Two-Fence Candidate Scan Projection -/

/--
  **§7.1 (`two_fence_scan_bounds`)**:
  For a relaxed sample `r` bracketed by SC fences `G` and `J` (`G -sb-> r -sb-> J`) reading
  an SC modification `w` (`w -rf-> r`) whose modification-order successor is an SC write `y`
  (`w -mo-> y`), C++20 operation-to-fence and fence-to-operation coherence imply:
    `w <_S J`  and  `G <_S y`.
-/
theorem two_fence_scan_bounds {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {fG r fJ w y : EvId}
    (hG : (G.ev fG).isSCFence) (hJ : (G.ev fJ).isSCFence)
    (hwSC : (G.ev w).isSC) (hySC : (G.ev y).isSC)
    (hGr : G.sb fG r) (hrJ : G.sb r fJ)
    (hrf : G.rf w r) (hmo : G.mo w y) :
    G.sc w fJ ∧ G.sc fG y :=
  ⟨hc.sc_op_to_fence w r fJ hwSC hJ hrf hrJ,
   hc.sc_fence_to_op fG r w y hG hySC hGr hrf hmo⟩

/--
  **Projection Cut Consistency (`two_fence_cut_consistent`)**:
  Under `G -sb-> r -sb-> J`, all four boundary inequalities `G <_S J`, `w <_S J`,
  `G <_S y`, and `w <_S y` hold in `G.sc`, so placing `r` in the open cut
  `max(G, w) < r < min(J, y)` introduces no cycle with `S` or `mo`.
-/
theorem two_fence_cut_consistent {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {fG r fJ w y : EvId}
    (hG : (G.ev fG).isSCFence) (hJ : (G.ev fJ).isSCFence)
    (hwSC : (G.ev w).isSC) (hySC : (G.ev y).isSC)
    (hGr : G.sb fG r) (hrJ : G.sb r fJ)
    (hrf : G.rf w r) (hmo : G.mo w y) :
    G.sc fG fJ ∧ G.sc w fJ ∧ G.sc fG y ∧ G.sc w y := by
  have hGJ : G.sc fG fJ :=
    hc.sc_sb fG fJ hG.2 hJ.2 (hc.sb_trans fG r fJ hGr hrJ)
  have ⟨hwJ, hGy⟩ := two_fence_scan_bounds hc hG hJ hwSC hySC hGr hrJ hrf hmo
  have hwy : G.sc w y := hc.sc_mo w y hwSC hySC hmo
  exact ⟨hGJ, hwJ, hGy, hwy⟩

/-! ## §7.1 Filtered Predecessor Step Inside §5 -/

/--
  **§7.1 (`filtered_predecessor_settled`)**:
  At the earliest disputed fresh displacement `c`, let `o` be the earlier SC offer store
  to `D[i]`, `b` its installing CAS, `v` the acquiring validation reading `b`, `r` the
  relaxed filter on `D[i]`, and `fG` the publishing claim's SC fence with `fG <_S c`.
  Then for the write `w` read by `r` (`w -rf-> r`, `w` SC):
  1. Either `w = o` (so `r` triggers a full SC visit; and if `r_sc` is the triggered SC
     reload with `r -sb-> r_sc` reading `w2`, then `w2 = o ∨ o -mo-> w2` by `co_rr`), OR
  2. `o -mo-> w` AND `w <_S fG <_S c` (so `o` was already superseded strictly before `c`).
-/
theorem filtered_predecessor_settled {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {lD : Loc} {o b v r fG c w : EvId}
    (hoW : (G.ev o).isWriteAt lD) (hrR : (G.ev r).isReadAt lD)
    (hwSC : (G.ev w).isSC) (hfG : (G.ev fG).isSCFence)
    (h_ob : G.sb o b) (h_bv : G.sw b v) (h_vr : G.sb v r)
    (h_rG : G.sb r fG) (h_Gc : G.sc fG c) (hrf : G.rf w r) :
    (w = o ∧ ∀ r_sc w2, (G.ev r_sc).isReadAt lD → G.sb r r_sc → G.rf w2 r_sc →
        o = w2 ∨ G.mo o w2) ∨
    (G.mo o w ∧ G.sc w fG ∧ G.sc w c) := by
  have h_or_hb : G.hb o r :=
    G.hb_trans (G.hb_of_sb h_ob) (G.hb_trans (G.hb_of_sw h_bv) (G.hb_of_sb h_vr))
  cases hc.co_wr lD o w r hoW hrR h_or_hb hrf with
  | inl heq =>
    left
    refine ⟨heq.symm, fun r_sc w2 hrsc hrr hrf2 => ?_⟩
    subst heq
    exact hc.co_rr lD o w2 r r_sc hrR hrsc (G.hb_of_sb hrr) hrf hrf2
  | inr hmo =>
    right
    have hwG : G.sc w fG := hc.sc_op_to_fence w r fG hwSC hfG hrf h_rG
    exact ⟨hmo, hwG, hc.sc_trans w fG c hwG h_Gc⟩

/-! ## §7.2 Genuine Happens-Before Edges for Ordinary Payloads -/

/-- **§7.2(1) Initialization to Copy (`init_to_copy_hb`)**:
    Payload initialization `eInit` sequenced-before releasing root publication `bRel`,
    acquired by reader validation `vAcq`, sequenced-before reader copy `eCopy`,
    establishes `eInit -hb-> eCopy`. -/
theorem init_to_copy_hb {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {eInit bRel vAcq eCopy : EvId}
    (h1 : G.sb eInit bRel)
    (h2 : G.rf bRel vAcq)
    (hRel : (G.ev bRel).ord.isRel = true)
    (hAcq : (G.ev vAcq).ord.isAcq = true)
    (h3 : G.sb vAcq eCopy) :
    G.hb eInit eCopy :=
  G.hb_trans (G.hb_of_sb h1)
    (G.hb_trans (G.hb_of_sw (hc.sw_direct bRel vAcq h2 hRel hAcq))
                (G.hb_of_sb h3))

/-- **§7.2(2) Writer-to-Writer & Cross-Root Ownership Transfer (`writer_to_writer_cross_root_hb`)**:
    A writer's payload initialization `eW1` sequenced-before a releasing directory store
    `dRel` (returning `FREE(j)`), acquired by a subsequent writer's claim RMW `dAcq`
    (even on a different root `q' ≠ q`), sequenced-before `eW2`, establishes `eW1 -hb-> eW2`. -/
theorem writer_to_writer_cross_root_hb {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {eW1 dRel dAcq eW2 : EvId}
    (h1 : G.sb eW1 dRel)
    (h2 : G.rf dRel dAcq)
    (hRel : (G.ev dRel).ord.isRel = true)
    (hAcq : (G.ev dAcq).ord.isAcq = true)
    (h3 : G.sb dAcq eW2) :
    G.hb eW1 eW2 :=
  G.hb_trans (G.hb_of_sb h1)
    (G.hb_trans (G.hb_of_sw (hc.sw_direct dRel dAcq h2 hRel hAcq))
                (G.hb_of_sb h3))

/-- **Multi-Hop Rejection/Reclaim Relay (`writer_chain_hb`)**:
    A rejected claimant that acquires `FREE(j)` and releases `FREE(j)` relays `hb`
    across arbitrarily many rejection/reclaim/cross-root hops even without touching payload. -/
theorem writer_chain_hb {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {eW1 dRel1 dAcq1 dRel2 dAcq2 eW2 : EvId}
    (h1 : G.sb eW1 dRel1) (h2 : G.rf dRel1 dAcq1)
    (hR1 : (G.ev dRel1).ord.isRel = true) (hA1 : (G.ev dAcq1).ord.isAcq = true)
    (h3 : G.sb dAcq1 dRel2) (h4 : G.rf dRel2 dAcq2)
    (hR2 : (G.ev dRel2).ord.isRel = true) (hA2 : (G.ev dAcq2).ord.isAcq = true)
    (h5 : G.sb dAcq2 eW2) :
    G.hb eW1 eW2 :=
  G.hb_trans
    (writer_to_writer_cross_root_hb hc h1 h2 hR1 hA1 h3)
    (G.hb_trans (G.hb_of_sw (hc.sw_direct dRel2 dAcq2 h4 hR2 hA2))
                (G.hb_of_sb h5))

/-- **§7.2(3) Copy to Overwrite via Fence `J` (`copy_to_overwrite_hb`)**:
    Reader payload copy `eCopy` sequenced-before releasing unpin/update `aRel`, read by
    writer's relaxed scan sample `rRlx` before acquiring fence `fJ` (`rRlx -sb-> fJ`),
    sequenced-before payload overwrite `eOw`, establishes `eCopy -hb-> eOw`. -/
theorem copy_to_overwrite_hb {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {eCopy aRel rRlx fJ eOw : EvId}
    (h1 : G.sb eCopy aRel)
    (h2 : G.rf aRel rRlx)
    (hRel : (G.ev aRel).ord.isRel = true)
    (h3 : G.sb rRlx fJ)
    (hJkind : (G.ev fJ).kind = .fence)
    (hJacq : (G.ev fJ).ord.isAcq = true)
    (h4 : G.sb fJ eOw) :
    G.hb eCopy eOw :=
  G.hb_trans (G.hb_of_sb h1)
    (G.hb_trans (G.hb_of_sw (hc.sw_fence_acq aRel rRlx fJ h2 hRel h3 hJkind hJacq))
                (G.hb_of_sb h4))

/-- **§7.2(3b) Cancellation-to-Overwrite Path (`cancel_to_overwrite_hb`)**:
    When a third-party canceller performs a releasing/acquiring CAS `cRmw` on `A[t]`
    (acquiring the owner's `PREP`/`STAGED` release `aPrepRel`, which follows `eCopy`),
    and the subsequent writer's relaxed sample `rRlx` reads `cRmw` before acquiring fence `fJ`
    (which precedes payload overwrite `eOw`), we have `eCopy -hb-> eOw`. -/
theorem cancel_to_overwrite_hb {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {eCopy aPrepRel cRmw rRlx fJ eOw : EvId}
    (h1 : G.sb eCopy aPrepRel)
    (h2 : G.rf aPrepRel cRmw)
    (hPrepRel : (G.ev aPrepRel).ord.isRel = true)
    (hCrmwAcq : (G.ev cRmw).ord.isAcq = true)
    (hCrmwRel : (G.ev cRmw).ord.isRel = true)
    (h3 : G.rf cRmw rRlx)
    (h4 : G.sb rRlx fJ)
    (hJkind : (G.ev fJ).kind = .fence)
    (hJacq : (G.ev fJ).ord.isAcq = true)
    (h5 : G.sb fJ eOw) :
    G.hb eCopy eOw :=
  G.hb_trans (G.hb_of_sb h1)
    (G.hb_trans (G.hb_of_sw (hc.sw_direct aPrepRel cRmw h2 hPrepRel hCrmwAcq))
      (G.hb_trans (G.hb_of_sw (hc.sw_fence_acq cRmw rRlx fJ h3 hCrmwRel h4 hJkind hJacq))
                  (G.hb_of_sb h5)))

/-! ## §7.3 Streaming Progress Under Explicit `FP_SC` -/

/--
  **§7.3 Stable Record Fence Cutoff (`stable_record_fence_cutoff`)**:
  Under `FP_SC`, for any fixed final SC modification `w` of an `A` or `H` record and any
  infinite sequence of pairwise-distinct SC fences `fG : Nat → EvId`, there exists `n`
  such that `w <_S fG n`. Consequently, NO relaxed sample `r` after `fG n` (`fG n -sb-> r`)
  can read any modification `w0` strictly `mo`-earlier than `w` (`w0 -mo-> w`).
-/
theorem stable_record_fence_cutoff {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G) (hfp : FP_SC G)
    {w : EvId} (hwSC : (G.ev w).isSC)
    (fG : Nat → EvId)
    (hG_fence : ∀ n, (G.ev (fG n)).isSCFence)
    (hG_inj : ∀ m n, m ≠ n → fG m ≠ fG n) :
    ∃ n, G.sc w (fG n) ∧
      ∀ r w0, G.sb (fG n) r → G.rf w0 r → ¬ G.mo w0 w := by
  rcases hfp w fG hwSC (fun n => (hG_fence n).2) hG_inj with ⟨n, hwGn⟩
  refine ⟨n, hwGn, fun r w0 hGr hrf hmo => ?_⟩
  have hGnw : G.sc (fG n) w := hc.sc_fence_to_op (fG n) r w0 w (hG_fence n) hwSC hGr hrf hmo
  exact hc.sc_irrefl w (hc.sc_trans w (fG n) w hwGn hGnw)

/--
  **§7.3 SC Candidate Probe Breaks Permanently Pending Offer (`sc_probe_breaks_stale_offer`)**:
  Under `FP_SC`, for any permanently pending SC offer store `o` on `D[i]` and any infinite
  sequence of distinct SC candidate probes `probe n` on `D[i]` followed by relaxed preflight
  samples `filt n` (`probe n -sb-> filt n`), there exists `n` such that:
  1. `probe n` observes `o` or an `mo`-later write (`o = wp ∨ o -mo-> wp`), AND
  2. by read-read coherence (`co_rr`), `filt n` ALSO observes `o` or an `mo`-later write
     (`o = wf ∨ o -mo-> wf`), triggering a fresh SC visit whenever `o` is unchanged.
-/
theorem sc_probe_breaks_stale_offer {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G) (hfp : FP_SC G)
    {lD : Loc} {o : EvId}
    (hoW : (G.ev o).isWriteAt lD) (hoSC : (G.ev o).isSC)
    (probe filt : Nat → EvId)
    (hpR : ∀ n, (G.ev (probe n)).isReadAt lD)
    (hpSC : ∀ n, (G.ev (probe n)).isSC)
    (hpInj : ∀ m n, m ≠ n → probe m ≠ probe n)
    (hfR : ∀ n, (G.ev (filt n)).isReadAt lD)
    (hpf : ∀ n, G.sb (probe n) (filt n)) :
    ∃ n, ∀ wp wf, G.rf wp (probe n) → G.rf wf (filt n) →
      (o = wp ∨ G.mo o wp) ∧ (o = wf ∨ G.mo o wf) := by
  rcases hfp o probe hoSC hpSC hpInj with ⟨n, hon⟩
  refine ⟨n, fun wp wf hrfp hrff => ?_⟩
  have hp_vis : o = wp ∨ G.mo o wp :=
    hc.sc_read_vis lD o wp (probe n) hoW (hpR n) hoSC (hpSC n) hon hrfp
  have hrr : wp = wf ∨ G.mo wp wf :=
    hc.co_rr lD wp wf (probe n) (filt n) (hpR n) (hfR n) (G.hb_of_sb (hpf n)) hrfp hrff
  refine ⟨hp_vis, ?_⟩
  cases hp_vis with
  | inl heq => subst heq; exact hrr
  | inr hmo1 =>
    cases hrr with
    | inl heq => subst heq; exact Or.inr hmo1
    | inr hmo2 => exact Or.inr (hc.mo_trans o wp wf hmo1 hmo2)

/-! ## §7.3 Negative Control: Machine-Checked Stale-BUSY Counterexample -/

/-- Locations for the §7.3 counterexample (`R=1, f=0, d=1, T=1, B=P=2, S=1`). -/
inductive SBLoc where
  | root
  | dir0
  deriving DecidableEq, Repr

/-- Events for the infinite §7.3 stale-BUSY counterexample:
    - Thread A (designated): `aClaim` (SC `D[0] ← BUSY`), `aRootCAS` (SC `root[0] ← j`),
      `aStoreFree` (SC `D[0] ← FREE(x)`).
    - Thread B (continuing, separate lease, double-relaxed filter + candidate probe):
      for every `k : Nat`, `bVal k` (SC `root[0]` validation reading `aRootCAS`),
      `bFilt k` (relaxed load `D[0]` reading stale `aClaim`),
      `bProbe k` (relaxed load `D[0]` reading stale `aClaim`). -/
inductive SBEv where
  | aClaim
  | aRootCAS
  | aStoreFree
  | bVal (k : Nat)
  | bFilt (k : Nat)
  | bProbe (k : Nat)
  deriving DecidableEq, Repr

/-- Integer rank in the SC total order `S` (finite predecessors for every SC event!). -/
def sbIsSC : SBEv → Prop
  | .aClaim | .aRootCAS | .aStoreFree | .bVal _ => True
  | _ => False

def sbSCRank : SBEv → Nat
  | .aClaim     => 0
  | .aRootCAS   => 1
  | .aStoreFree => 2
  | .bVal k     => 3 + k
  | .bFilt k    => 3 + k -- non-SC (unused in `sc`)
  | .bProbe k   => 3 + k -- non-SC (unused in `sc`)

/-- Per-thread program-order rank for thread B (`bVal k < bFilt k < bProbe k < bVal (k+1)`). -/
def sbBRank : SBEv → Option Nat
  | .bVal k   => some (3 * k)
  | .bFilt k  => some (3 * k + 1)
  | .bProbe k => some (3 * k + 2)
  | _         => none

def sbARank : SBEv → Option Nat
  | .aClaim     => some 0
  | .aRootCAS   => some 1
  | .aStoreFree => some 2
  | _           => none

/-- Explicit axiomatic execution graph for the §7.3 stale-BUSY counterexample. -/
def staleBusyGraph : ExecGraph SBEv SBLoc Nat where
  ev
    | .aClaim     => ⟨.aClaim, some .dir0, .rmw, .sc, some 1⟩      -- BUSY = 1
    | .aRootCAS   => ⟨.aRootCAS, some .root, .rmw, .sc, some 2⟩    -- root = j
    | .aStoreFree => ⟨.aStoreFree, some .dir0, .write, .sc, some 0⟩ -- FREE(x) = 0
    | .bVal k     => ⟨.bVal k, some .root, .read, .sc, some 2⟩
    | .bFilt k    => ⟨.bFilt k, some .dir0, .read, .rlx, some 1⟩   -- stale BUSY!
    | .bProbe k   => ⟨.bProbe k, some .dir0, .read, .rlx, some 1⟩  -- stale BUSY!
  sb e1 e2 :=
    (∃ r1 r2, sbARank e1 = some r1 ∧ sbARank e2 = some r2 ∧ r1 < r2) ∨
    (∃ r1 r2, sbBRank e1 = some r1 ∧ sbBRank e2 = some r2 ∧ r1 < r2)
  rf w r :=
    (w = .aRootCAS ∧ ∃ k, r = .bVal k) ∨
    (w = .aClaim ∧ ∃ k, r = .bFilt k ∨ r = .bProbe k)
  mo w1 w2 :=
    w1 = .aClaim ∧ w2 = .aStoreFree
  sc e1 e2 := sbIsSC e1 ∧ sbIsSC e2 ∧ sbSCRank e1 < sbSCRank e2
  sw w r :=
    w = .aRootCAS ∧ ∃ k, r = .bVal k

/-- Exact topological rank witnessing acyclicity of `hb` in `staleBusyGraph`:
    `aClaim(0) < aRootCAS(1) < aStoreFree(2)` and `aRootCAS(1) < bVal k(3+3k) < bFilt k < bProbe k`.
    Crucially, `aStoreFree` has NO outgoing `sw` edge to thread B! -/
private def sbHbRank : SBEv → Nat
  | .aClaim     => 0
  | .aRootCAS   => 1
  | .aStoreFree => 2
  | .bVal k     => 3 + 3 * k
  | .bFilt k    => 4 + 3 * k
  | .bProbe k   => 5 + 3 * k

private theorem staleBusy_hb_rank {a b : SBEv} (h : staleBusyGraph.hb a b) :
    sbHbRank a < sbHbRank b := by
  induction h with
  | @base x y hstep =>
    cases hstep with
    | inl hsb =>
      cases hsb with
      | inl hA =>
        rcases hA with ⟨r1, r2, h1, h2, hlt⟩
        cases x <;> cases y <;> simp [sbARank] at h1 h2 <;> simp [sbHbRank] <;> omega
      | inr hB =>
        rcases hB with ⟨r1, r2, h1, h2, hlt⟩
        cases x <;> cases y <;> simp [sbBRank] at h1 h2 <;> simp [sbHbRank] <;> omega
    | inr hsw =>
      rcases hsw with ⟨rfl, k, rfl⟩
      simp [sbHbRank]; omega
  | trans _ _ ih1 ih2 => omega

/-- Key fact: `aStoreFree` NEVER happens-before any event in thread B. -/
private theorem staleBusy_not_hb_from_free {b : SBEv}
    (h : staleBusyGraph.hb .aStoreFree b) : False := by
  have hgen : ∀ x y, staleBusyGraph.hb x y → x = .aStoreFree → False := by
    intro x y hhb
    induction hhb with
    | @base x' y' hstep =>
      intro hx; subst hx
      cases hstep with
      | inl hsb =>
        cases hsb with
        | inl hA =>
          rcases hA with ⟨r1, r2, h1, h2, hlt⟩
          cases y' <;> simp [sbARank] at h1 h2 <;> omega
        | inr hB =>
          rcases hB with ⟨r1, _, h1, _, _⟩
          simp [sbBRank] at h1
      | inr hsw => cases hsw.1
    | trans _ _ ih1 _ =>
      intro hx; exact ih1 hx
  exact hgen .aStoreFree b h rfl

/--
  **§7.3 Machine-Checked Negative Control (`stale_busy_counterexample_consistent`)**:
  `staleBusyGraph` satisfies EVERY axiom of `ConsistentExec` AND `FP_SC`, yet thread B
  infinitely reads the stale `BUSY` value (`aClaim`) on both `bFilt k` and `bProbe k`
  for every `k : Nat` and never observes `aStoreFree`!
-/

private theorem sb_isSC_tag {a : SBEv} (h : (staleBusyGraph.ev a).isSC) : sbIsSC a := by
  cases a <;> first | trivial | cases h

private theorem sbSCRank_inj {a b : SBEv}
    (ha : (staleBusyGraph.ev a).isSC) (hb : (staleBusyGraph.ev b).isSC)
    (heq : sbSCRank a = sbSCRank b) : a = b := by
  cases a with
  | bFilt _ => cases ha
  | bProbe _ => cases ha
  | aClaim =>
    cases b with
    | aClaim => rfl | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank] at heq; try omega
  | aRootCAS =>
    cases b with
    | aRootCAS => rfl | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank] at heq; try omega
  | aStoreFree =>
    cases b with
    | aStoreFree => rfl | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank] at heq; try omega
  | bVal k1 =>
    cases b with
    | bVal k2 => simp [sbSCRank] at heq; rw [heq]
    | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank] at heq; try omega

private theorem sbSCRank_lt_of_hbRank_lt {a b : SBEv}
    (ha : (staleBusyGraph.ev a).isSC) (hb : (staleBusyGraph.ev b).isSC)
    (hlt : sbHbRank a < sbHbRank b) : sbSCRank a < sbSCRank b := by
  cases a with
  | bFilt _ => cases ha
  | bProbe _ => cases ha
  | aClaim =>
    cases b with
    | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank, sbHbRank] at hlt ⊢; try omega
  | aRootCAS =>
    cases b with
    | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank, sbHbRank] at hlt ⊢; try omega
  | aStoreFree =>
    cases b with
    | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank, sbHbRank] at hlt ⊢; try omega
  | bVal k1 =>
    cases b with
    | bFilt _ => cases hb | bProbe _ => cases hb
    | _ => simp [sbSCRank, sbHbRank] at hlt ⊢; try omega

theorem stale_busy_counterexample_consistent :
    ConsistentExec staleBusyGraph ∧ FP_SC staleBusyGraph ∧
    (∀ k : Nat, staleBusyGraph.rf .aClaim (.bFilt k) ∧ staleBusyGraph.rf .aClaim (.bProbe k)) := by
  refine ⟨?_, ?_, fun k => ⟨Or.inr ⟨rfl, k, Or.inl rfl⟩, Or.inr ⟨rfl, k, Or.inr rfl⟩⟩⟩
  · -- Prove every axiom of `ConsistentExec staleBusyGraph`
    refine
      { sb_trans := fun a b c h1 h2 => by
          cases h1 with
          | inl hA1 =>
            cases h2 with
            | inl hA2 =>
              rcases hA1 with ⟨r1, r2, ha, hb1, hlt1⟩
              rcases hA2 with ⟨r2', r3, hb2, hc, hlt2⟩
              rw [hb1] at hb2; cases hb2
              exact Or.inl ⟨r1, r3, ha, hc, Nat.lt_trans hlt1 hlt2⟩
            | inr hB2 =>
              rcases hA1 with ⟨_, _, _, hb1, _⟩
              rcases hB2 with ⟨_, _, hb2, _, _⟩
              cases b <;> simp [sbARank, sbBRank] at hb1 hb2
          | inr hB1 =>
            cases h2 with
            | inl hA2 =>
              rcases hB1 with ⟨_, _, _, hb1, _⟩
              rcases hA2 with ⟨_, _, hb2, _, _⟩
              cases b <;> simp [sbARank, sbBRank] at hb1 hb2
            | inr hB2 =>
              rcases hB1 with ⟨r1, r2, ha, hb1, hlt1⟩
              rcases hB2 with ⟨r2', r3, hb2, hc, hlt2⟩
              rw [hb1] at hb2; cases hb2
              exact Or.inr ⟨r1, r3, ha, hc, Nat.lt_trans hlt1 hlt2⟩
        sb_irrefl := fun a h => by
          cases h with
          | inl hA => rcases hA with ⟨r1, r2, h1, h2, hlt⟩; rw [h1] at h2; cases h2; omega
          | inr hB => rcases hB with ⟨r1, r2, h1, h2, hlt⟩; rw [h1] at h2; cases h2; omega
        mo_trans := fun a b c h1 h2 => by
          rcases h1 with ⟨rfl, rfl⟩; cases h2.1
        mo_irrefl := fun a h => by rcases h with ⟨h1, h2⟩; rw [h1] at h2; cases h2
        mo_total := fun l w1 w2 hw1 hw2 hne => by
          cases w1 <;> cases w2 <;>
            simp [staleBusyGraph, Event.isWriteAt, OpKind.isWrite] at hw1 hw2 hne ⊢
          all_goals first
            | exact Or.inl ⟨rfl, rfl⟩
            | exact Or.inr ⟨rfl, rfl⟩
            | (rw [← hw1] at hw2; cases hw2)
        rf_types := fun w r hrf => by
          cases hrf with
          | inl h =>
            rcases h with ⟨rfl, k, rfl⟩
            exact ⟨.root, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          | inr h =>
            rcases h with ⟨rfl, k, hbr⟩
            cases hbr with
            | inl heq => subst heq; exact ⟨.dir0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            | inr heq => subst heq; exact ⟨.dir0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rf_unique := fun w1 w2 r h1 h2 => by
          cases h1 with
          | inl ha =>
            rcases ha with ⟨rfl, k1, rfl⟩
            cases h2 with
            | inl hb => exact hb.1.symm
            | inr hb => rcases hb with ⟨_, k2, h⟩; cases h with | inl h => cases h | inr h => cases h
          | inr ha =>
            rcases ha with ⟨rfl, k1, hbr1⟩
            cases h2 with
            | inl hb =>
              rcases hb with ⟨_, k2, heq⟩
              cases hbr1 with | inl h => rw [h] at heq; cases heq | inr h => rw [h] at heq; cases heq
            | inr hb => exact hb.1.symm
        sw_direct := fun w r hrf hRel hAcq => by
          cases hrf with
          | inl h => exact h
          | inr h =>
            rcases h with ⟨rfl, k, hbr⟩
            cases hbr with
            | inl heq => subst heq; simp [staleBusyGraph, Ordering.isAcq] at hAcq
            | inr heq => subst heq; simp [staleBusyGraph, Ordering.isAcq] at hAcq
        sw_fence_acq := fun _ _ f _ _ _ hfk _ => by
          cases f <;> simp [staleBusyGraph] at hfk
        sw_fence_rel := fun f _ _ _ hfk _ _ _ => by
          cases f <;> simp [staleBusyGraph] at hfk
        sw_fence_both := fun f1 _ _ _ _ hfk _ _ _ _ _ => by
          cases f1 <;> simp [staleBusyGraph] at hfk
        hb_irrefl := fun a h => by
          have := staleBusy_hb_rank h; omega
        co_wr := fun l w1 w2 r hw1 hrR hhb hrf => by
          cases hrf with
          | inl h =>
            rcases h with ⟨rfl, k, rfl⟩
            cases w1 <;> simp [staleBusyGraph, Event.isWriteAt, Event.isReadAt, OpKind.isWrite, OpKind.isRead] at hw1 hrR
            · exact False.elim (by rw [← hw1] at hrR; cases hrR)
            · exact Or.inl rfl
            · exact False.elim (by rw [← hw1] at hrR; cases hrR)
          | inr h =>
            rcases h with ⟨rfl, k, hbr⟩
            cases hbr with
            | inl heq =>
              subst heq
              cases w1 <;> simp [staleBusyGraph, Event.isWriteAt, Event.isReadAt, OpKind.isWrite, OpKind.isRead] at hw1 hrR
              · exact Or.inl rfl
              · exact False.elim (by rw [← hw1] at hrR; cases hrR)
              · exact False.elim (staleBusy_not_hb_from_free hhb)
            | inr heq =>
              subst heq
              cases w1 <;> simp [staleBusyGraph, Event.isWriteAt, Event.isReadAt, OpKind.isWrite, OpKind.isRead] at hw1 hrR
              · exact Or.inl rfl
              · exact False.elim (by rw [← hw1] at hrR; cases hrR)
              · exact False.elim (staleBusy_not_hb_from_free hhb)
        co_rr := fun l w1 w2 r1 r2 hr1 hr2 hhb hrf1 hrf2 => by
          cases hrf1 with
          | inl h1 =>
            rcases h1 with ⟨rfl, k1, rfl⟩
            cases hrf2 with
            | inl h2 => rcases h2 with ⟨rfl, _, _⟩; exact Or.inl rfl
            | inr h2 =>
              rcases h2 with ⟨rfl, k2, hbr⟩
              cases hbr with
              | inl heq =>
                subst heq; simp [staleBusyGraph, Event.isReadAt] at hr1 hr2
                exact False.elim (by rw [← hr1.2] at hr2; cases hr2.2)
              | inr heq =>
                subst heq; simp [staleBusyGraph, Event.isReadAt] at hr1 hr2
                exact False.elim (by rw [← hr1.2] at hr2; cases hr2.2)
          | inr h1 =>
            rcases h1 with ⟨rfl, k1, hbr1⟩
            cases hrf2 with
            | inl h2 =>
              rcases h2 with ⟨rfl, k2, rfl⟩
              cases hbr1 with
              | inl heq =>
                subst heq; simp [staleBusyGraph, Event.isReadAt] at hr1 hr2
                exact False.elim (by rw [← hr1.2] at hr2; cases hr2.2)
              | inr heq =>
                subst heq; simp [staleBusyGraph, Event.isReadAt] at hr1 hr2
                exact False.elim (by rw [← hr1.2] at hr2; cases hr2.2)
            | inr h2 => rcases h2 with ⟨rfl, _, _⟩; exact Or.inl rfl
        sc_trans := fun a b c h1 h2 => ⟨h1.1, h2.2.1, Nat.lt_trans h1.2.2 h2.2.2⟩
        sc_irrefl := fun a h => Nat.lt_irrefl _ h.2.2
        sc_total := fun a b ha hb hne => by
          have hneq : sbSCRank a ≠ sbSCRank b := fun h => hne (sbSCRank_inj ha hb h)
          cases Nat.lt_or_gt_of_ne hneq with
          | inl hlt => exact Or.inl ⟨sb_isSC_tag ha, sb_isSC_tag hb, hlt⟩
          | inr hgt => exact Or.inr ⟨sb_isSC_tag hb, sb_isSC_tag ha, hgt⟩
        sc_mo := fun w1 w2 _ _ hmo => by
          rcases hmo with ⟨rfl, rfl⟩; simp [staleBusyGraph, sbIsSC, sbSCRank]
        sc_sb := fun a b ha hb hhb =>
          ⟨sb_isSC_tag ha, sb_isSC_tag hb, sbSCRank_lt_of_hbRank_lt ha hb (staleBusy_hb_rank (staleBusyGraph.hb_of_sb hhb))⟩
        sc_op_to_fence := fun _ _ f _ hff _ _ => by
          cases f <;> simp [staleBusyGraph, Event.isSCFence] at hff
        sc_fence_to_op := fun f _ _ _ hff _ _ _ _ => by
          cases f <;> simp [staleBusyGraph, Event.isSCFence] at hff
        sc_read_vis := fun l w1 w2 r hw1 hrR hw1SC hrSC hsc hrf => by
          cases hrf with
          | inl h =>
            rcases h with ⟨rfl, k, rfl⟩
            cases w1 <;> simp [staleBusyGraph, Event.isWriteAt, Event.isReadAt, OpKind.isWrite, OpKind.isRead] at hw1 hrR
            · exact False.elim (by rw [← hw1] at hrR; cases hrR)
            · exact Or.inl rfl
            · exact False.elim (by rw [← hw1] at hrR; cases hrR)
          | inr h =>
            rcases h with ⟨rfl, k, hbr⟩
            cases hbr with
            | inl heq => subst heq; simp [staleBusyGraph, Event.isSC] at hrSC
            | inr heq => subst heq; simp [staleBusyGraph, Event.isSC] at hrSC }
  · -- Prove `FP_SC staleBusyGraph`: every SC event has strictly finite SC rank `sbSCRank`,
    -- and `sbSCRank` is injective on SC events!
    intro w seq hwSC hseqSC hinj
    -- Pigeonhole: among `seq 0, ..., seq (sbSCRank w + 1)`, there are `sbSCRank w + 2`
    -- distinct SC events, so they cannot all have `sbSCRank (seq i) ≤ sbSCRank w`.
    have hrank_inj : ∀ m n, sbSCRank (seq m) = sbSCRank (seq n) → m = n := by
      intro m n heq
      apply Classical.byContradiction
      intro hne
      exact hinj m n hne (sbSCRank_inj (hseqSC m) (hseqSC n) heq)
    -- By pigeonhole over `Fin (sbSCRank w + 2)`, some `n` has `sbSCRank w < sbSCRank (seq n)`
    have hex : ∃ n, sbSCRank w < sbSCRank (seq n) := by
      -- Prove generally: an injective function `f : Nat → Nat` cannot be bounded by `B`
      have hgen : ∀ (B : Nat) (f : Nat → Nat),
          (∀ m n, f m = f n → m = n) → ∃ n, B < f n := by
        intro B
        induction B with
        | zero =>
          intro f hf
          by_cases h0 : f 0 = 0
          · refine ⟨1, ?_⟩
            have hne : f 1 ≠ f 0 := fun h => by have := hf 1 0 h; omega
            omega
          · exact ⟨0, by omega⟩
        | succ B ih =>
          intro f hf
          -- Consider `f` shifted or check if any `k` hits `B + 1`
          by_cases hhit : ∃ k, f k = B + 1
          · rcases hhit with ⟨k0, hk0⟩
            -- Build injective `g` avoiding `k0` and mapping `> B + 1` down by 1
            let g : Nat → Nat := fun m =>
              let idx := if m < k0 then m else m + 1
              if f idx ≤ B then f idx else f idx - 1
            have hg_inj : ∀ m n, g m = g n → m = n := by
              intro m n hgn
              dsimp only [g] at hgn
              let im := if m < k0 then m else m + 1
              let in_ := if n < k0 then n else n + 1
              have him_ne : im ≠ k0 := by dsimp only [im]; split <;> omega
              have hin_ne : in_ ≠ k0 := by dsimp only [in_]; split <;> omega
              have hfim_ne : f im ≠ B + 1 := fun h => him_ne (hf im k0 (h.trans hk0.symm))
              have hfin_ne : f in_ ≠ B + 1 := fun h => hin_ne (hf in_ k0 (h.trans hk0.symm))
              have hfeq : f im = f in_ := by
                change (if f im ≤ B then f im else f im - 1) = (if f in_ ≤ B then f in_ else f in_ - 1) at hgn
                split at hgn <;> split at hgn <;> omega
              have hidx := hf im in_ hfeq
              dsimp only [im, in_] at hidx
              split at hidx <;> split at hidx <;> omega
            rcases ih g hg_inj with ⟨m, hm⟩
            let idx := if m < k0 then m else m + 1
            have hidx_ne : idx ≠ k0 := by dsimp only [idx]; split <;> omega
            have hf_ne : f idx ≠ B + 1 := fun h => hidx_ne (hf idx k0 (h.trans hk0.symm))
            refine ⟨idx, ?_⟩
            dsimp only [g] at hm
            change B < (if f idx ≤ B then f idx else f idx - 1) at hm
            split at hm <;> omega
          · rcases ih f hf with ⟨n, hn⟩
            refine ⟨n, ?_⟩
            have hne : f n ≠ B + 1 := fun h => hhit ⟨n, h⟩
            omega
      exact hgen (sbSCRank w) (fun n => sbSCRank (seq n)) hrank_inj
    rcases hex with ⟨n, hlt⟩
    exact ⟨n, sb_isSC_tag hwSC, sb_isSC_tag (hseqSC n), hlt⟩

/-! ## Combined pass: Independent Evaluation of Combined Search and Preflight -/

/-- Position of a predecessor offer index relative to the first successful claim position `m`
    in the Combined pass cyclic permutation `1 .. S`. -/
inductive AppAPosition where
  | prefixProbe   -- position `< m`: observed by post-validation SC search probe
  | claimSlot     -- position `= m`: the claimed entry itself was `FREE`, so offer already settled
  | suffixHint    -- position `> m`: observed by relaxed hint after claim, before fence `G`
  deriving DecidableEq, Repr

/--
  **Combined pass.2 Independent Safety Theorem (`appendixA_combined_safety`)**:
  For a fresh displacer `c` using combined search-and-preflight with first successful claim
  at position `m` and candidate fence `fG <_S c`, an earlier SC offer `o` on `D[i]` at ANY
  position (`prefixProbe`, `claimSlot`, or `suffixHint`) either triggers a full visit on `o`
  or is already `mo`-superseded strictly before `c` in SC order `S`.
-/
theorem appendixA_combined_safety {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {lD : Loc} {o b v obs fG c w : EvId}
    (pos : AppAPosition)
    (hoW : (G.ev o).isWriteAt lD)
    (hobsR : (G.ev obs).isReadAt lD)
    (hwSC : (G.ev w).isSC) (hfG : (G.ev fG).isSCFence)
    (h_ob : G.sb o b) (h_bv : G.sw b v) (h_vo : G.sb v obs)
    (h_oG : G.sb obs fG) (h_Gc : G.sc fG c) (hrf : G.rf w obs)
    (hclaimSettled : pos = .claimSlot → w ≠ o) :
    (pos ≠ .claimSlot ∧ w = o) ∨ (G.mo o w ∧ G.sc w c) := by
  have h_res := filtered_predecessor_settled hc hoW hobsR hwSC hfG h_ob h_bv h_vo h_oG h_Gc hrf
  cases h_res with
  | inl h =>
    cases pos with
    | claimSlot => exact absurd h.1 (hclaimSettled rfl)
    | prefixProbe => exact Or.inl ⟨by decide, h.1⟩
    | suffixHint => exact Or.inl ⟨by decide, h.1⟩
  | inr h =>
    exact Or.inr ⟨h.1, h.2.2⟩

/--
  **Combined pass.3 Exact Initial Directory Observation Count (`appendixA_obs_count`)**:
  If the first successful claim occurs at 1-based position `m` (`1 ≤ m ≤ S`), the combined
  algorithm performs `m` SC search probes plus `S - m` relaxed suffix hints, totaling
  exactly `S` initial directory observations (vs. `S` relaxed hints + `m` SC probes = `S + m`
  in the separate streaming variant).
-/
theorem appendixA_obs_count {S m : Nat} (hm : m ≤ S) :
    m + (S - m) = S ∧ (S + m) - (m + (S - m)) = m := by
  omega

/-- If a reader obtains even one word from a later writer, its final
    sequence validation cannot read the old even publication. Sequence
    non-wrap, writer serialization, and the initial acquire that excludes
    older data are separate obligations outside this local lemma. -/
theorem seqlock_no_old_validation {EvId Loc Val : Type}
    {G : ExecGraph EvId Loc Val} (hc : ConsistentExec G)
    {seq : Loc} {old odd fw w r fr check : EvId}
    (ho : (G.ev odd).isWriteAt seq) (hv : (G.ev check).isReadAt seq)
    (hlater : G.mo old odd)
    (hodd : G.sb odd fw) (hfw : (G.ev fw).kind = .fence)
    (hrel : (G.ev fw).ord.isRel = true) (hw : G.sb fw w)
    (hword : G.rf w r)
    (hr : G.sb r fr) (hfr : (G.ev fr).kind = .fence)
    (hacq : (G.ev fr).ord.isAcq = true) (hcheck : G.sb fr check) :
    ¬ G.rf old check := by
  intro hbad
  have hsync := hc.sw_fence_both fw w r fr hw hfw hrel hword hr hfr hacq
  have hb : G.hb odd check :=
    G.hb_trans (G.hb_of_sb hodd) (G.hb_trans (G.hb_of_sw hsync) (G.hb_of_sb hcheck))
  cases hc.co_wr seq odd old check ho hv hb hbad with
  | inl heq => subst old; exact hc.mo_irrefl odd hlater
  | inr hrev => exact hc.mo_irrefl old (hc.mo_trans old odd old hlater hrev)

end B2.WeakMemory
