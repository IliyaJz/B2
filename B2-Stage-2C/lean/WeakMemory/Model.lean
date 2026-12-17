/-!
# B2 Stage 2C — Axiomatic C++20 / RC11 Weak-Memory Model

This module defines a self-contained, zero-dependency Lean 4 formalization of the
C++20 / RC11 axiomatic memory model primitives used in **Section 7**:

- Event kinds: non-atomic (`na`) read/write (ordinary payload), atomic (`rlx`, `acq`,
  `rel`, `acq_rel`, `sc`) load/store/RMW, and fences (`acq`, `rel`, `acq_rel`, `sc`).
- Execution graphs (`ExecGraph`) with:
  - `sb` (sequenced-before / program order),
  - `rf` (reads-from),
  - `mo` (modification order, per-location strict total order on writes),
  - `sc` (strict total order $\mathcal S$ on all SC operations and SC fences),
  - `sw` (synchronizes-with: direct release-acquire and fence-based),
  - `hb` (happens-before: transitive closure of `sb ∪ sw`).
- Explicit C++20 coherence & SC-fence axioms (`ConsistentExec`):
  - `mo_trans`, `mo_irrefl`, `mo_total_same_loc`
  - `sc_trans`, `sc_irrefl`, `sc_total`
  - `co_wr` (write-read coherence: $w \xrightarrow{hb} r \land w' \xrightarrow{rf} r \implies w = w' \lor w \xrightarrow{mo} w'$)
  - `co_rr` (read-read coherence: $r_1 \xrightarrow{hb} r_2 \land w_1 \xrightarrow{rf} r_1 \land w_2 \xrightarrow{rf} r_2 \implies w_1 = w_2 \lor w_1 \xrightarrow{mo} w_2$)
  - `sc_mo` (SC order agrees with `mo` on SC writes)
  - `sc_sb` (SC order agrees with `sb` on SC events)
  - `sc_op_to_fence` (C++20 [atomics.fences]: if relaxed read $r$ reads SC write $w$ and $r \xrightarrow{sb} F_{sc}$, then $w <_{\mathcal S} F_{sc}$)
  - `sc_fence_to_op` (C++20 [atomics.fences]: if $F_{sc} \xrightarrow{sb} r$, $w \xrightarrow{rf} r$, and $w \xrightarrow{mo} y$ with $y$ SC, then $F_{sc} <_{\mathcal S} y$)
  - `sc_read_visibility` (if an SC write $w$ precedes an SC read $r$ in $\mathcal S$, then $r$ reads $w$ or an `mo`-later write)
  - `hb_irrefl` (happens-before acyclicity)
- Explicit separation of **finite-prefix permissibility**, **infinite visibility (`FP_SC`)**,
  and **GPU scheduling** (never conflating memory-order rules with hardware progress).
-/

namespace B2.WeakMemory

/-- Memory orderings following C++20 `[atomics.order]`. -/
inductive Ordering where
  | na      -- non-atomic (ordinary payload access)
  | rlx     -- memory_order_relaxed
  | acq     -- memory_order_acquire
  | rel     -- memory_order_release
  | acq_rel -- memory_order_acq_rel
  | sc      -- memory_order_seq_cst
  deriving DecidableEq, Repr

/-- Event operation kinds. -/
inductive OpKind where
  | read
  | write
  | rmw
  | fence
  deriving DecidableEq, Repr

def Ordering.isAcq : Ordering → Bool
  | .acq | .acq_rel | .sc => true
  | _ => false

def Ordering.isRel : Ordering → Bool
  | .rel | .acq_rel | .sc => true
  | _ => false

def Ordering.isSC : Ordering → Bool
  | .sc => true
  | _ => false

def OpKind.isWrite : OpKind → Bool
  | .write | .rmw => true
  | _ => false

def OpKind.isRead : OpKind → Bool
  | .read | .rmw => true
  | _ => false

/-- An event in an axiomatic weak-memory execution graph. -/
structure Event (EvId Loc Val : Type) where
  id   : EvId
  loc  : Option Loc      -- `none` for fences, `some l` for memory accesses
  kind : OpKind
  ord  : Ordering
  val  : Option Val      -- value read or written (optional)

def Event.isSC {EvId Loc Val : Type} (e : Event EvId Loc Val) : Prop :=
  e.ord = .sc

def Event.isSCFence {EvId Loc Val : Type} (e : Event EvId Loc Val) : Prop :=
  e.kind = .fence ∧ e.ord = .sc

def Event.isWriteAt {EvId Loc Val : Type} (e : Event EvId Loc Val) (l : Loc) : Prop :=
  e.kind.isWrite = true ∧ e.loc = some l

def Event.isReadAt {EvId Loc Val : Type} (e : Event EvId Loc Val) (l : Loc) : Prop :=
  e.kind.isRead = true ∧ e.loc = some l

def Event.isNA {EvId Loc Val : Type} (e : Event EvId Loc Val) : Prop :=
  e.ord = .na

/-- Transitive closure of a binary relation. -/
inductive TC {α : Type} (R : α → α → Prop) : α → α → Prop where
  | base {a b} : R a b → TC R a b
  | trans {a b c} : TC R a b → TC R b c → TC R a c

/-- An axiomatic execution graph over event IDs `EvId`. -/
structure ExecGraph (EvId Loc Val : Type) where
  ev : EvId → Event EvId Loc Val
  sb : EvId → EvId → Prop  -- sequenced-before (strict partial order per thread)
  rf : EvId → EvId → Prop  -- reads-from (write → read at same location)
  mo : EvId → EvId → Prop  -- modification order (strict total order per location)
  sc : EvId → EvId → Prop  -- SC total order `S` on SC events/fences
  sw : EvId → EvId → Prop  -- synchronizes-with (direct rel-acq and fence-based)

/-- Happens-before `hb` is the transitive closure of `sb ∪ sw`. -/
def ExecGraph.hb {EvId Loc Val : Type} (G : ExecGraph EvId Loc Val) : EvId → EvId → Prop :=
  TC (fun a b => G.sb a b ∨ G.sw a b)

theorem ExecGraph.hb_of_sb {EvId Loc Val : Type} {G : ExecGraph EvId Loc Val} {a b : EvId}
    (h : G.sb a b) : G.hb a b :=
  TC.base (Or.inl h)

theorem ExecGraph.hb_of_sw {EvId Loc Val : Type} {G : ExecGraph EvId Loc Val} {a b : EvId}
    (h : G.sw a b) : G.hb a b :=
  TC.base (Or.inr h)

theorem ExecGraph.hb_trans {EvId Loc Val : Type} {G : ExecGraph EvId Loc Val} {a b c : EvId}
    (h1 : G.hb a b) (h2 : G.hb b c) : G.hb a c :=
  TC.trans h1 h2

/--
  **C++20 / RC11 Execution Consistency (`ConsistentExec`)**:
  Selected local rules only. This is not the full C++20 or RC11 model.
-/
structure ConsistentExec {EvId Loc Val : Type} (G : ExecGraph EvId Loc Val) : Prop where
  -- `sb` is a strict partial order
  sb_trans  : ∀ a b c, G.sb a b → G.sb b c → G.sb a c
  sb_irrefl : ∀ a, ¬ G.sb a a
  -- `mo` is a strict partial order, total on writes to the same location
  mo_trans  : ∀ a b c, G.mo a b → G.mo b c → G.mo a c
  mo_irrefl : ∀ a, ¬ G.mo a a
  mo_total  : ∀ l w1 w2, (G.ev w1).isWriteAt l → (G.ev w2).isWriteAt l →
      w1 ≠ w2 → G.mo w1 w2 ∨ G.mo w2 w1
  -- `rf` links writes to reads at the same location, and each read has at most one rf-source
  rf_types  : ∀ w r, G.rf w r → ∃ l, (G.ev w).isWriteAt l ∧ (G.ev r).isReadAt l
  rf_unique : ∀ w1 w2 r, G.rf w1 r → G.rf w2 r → w1 = w2
  -- Direct and fence-based `sw` rules (C++20 [atomics.fences])
  sw_direct : ∀ w r, G.rf w r → (G.ev w).ord.isRel = true → (G.ev r).ord.isAcq = true → G.sw w r
  sw_fence_acq : ∀ w r f, G.rf w r → (G.ev w).ord.isRel = true →
      G.sb r f → (G.ev f).kind = .fence → (G.ev f).ord.isAcq = true → G.sw w f
  sw_fence_rel : ∀ f w r, G.sb f w → (G.ev f).kind = .fence → (G.ev f).ord.isRel = true →
      G.rf w r → (G.ev r).ord.isAcq = true → G.sw f r
  sw_fence_both : ∀ f1 w r f2, G.sb f1 w → (G.ev f1).kind = .fence → (G.ev f1).ord.isRel = true →
      G.rf w r → G.sb r f2 → (G.ev f2).kind = .fence → (G.ev f2).ord.isAcq = true → G.sw f1 f2
  -- Happens-before acyclicity
  hb_irrefl : ∀ a, ¬ G.hb a a
  -- Coherence axioms (C++20 [intro.races])
  co_wr : ∀ l w1 w2 r, (G.ev w1).isWriteAt l → (G.ev r).isReadAt l →
      G.hb w1 r → G.rf w2 r → w1 = w2 ∨ G.mo w1 w2
  co_rr : ∀ l w1 w2 r1 r2, (G.ev r1).isReadAt l → (G.ev r2).isReadAt l →
      G.hb r1 r2 → G.rf w1 r1 → G.rf w2 r2 → w1 = w2 ∨ G.mo w1 w2
  -- SC total order `S` on SC events
  sc_trans  : ∀ a b c, G.sc a b → G.sc b c → G.sc a c
  sc_irrefl : ∀ a, ¬ G.sc a a
  sc_total  : ∀ a b, (G.ev a).isSC → (G.ev b).isSC → a ≠ b → G.sc a b ∨ G.sc b a
  sc_mo     : ∀ w1 w2, (G.ev w1).isSC → (G.ev w2).isSC → G.mo w1 w2 → G.sc w1 w2
  sc_sb     : ∀ a b, (G.ev a).isSC → (G.ev b).isSC → G.sb a b → G.sc a b
  -- C++20 SC fence-to-operation and operation-to-fence coherence rules (§7.1)
  sc_op_to_fence : ∀ w r f, (G.ev w).isSC → (G.ev f).isSCFence →
      G.rf w r → G.sb r f → G.sc w f
  sc_fence_to_op : ∀ f r w y, (G.ev f).isSCFence → (G.ev y).isSC →
      G.sb f r → G.rf w r → G.mo w y → G.sc f y
  -- SC read visibility: an SC read after an SC write `w` in `S` reads `w` or an `mo`-later write
  sc_read_vis : ∀ l w1 w2 r, (G.ev w1).isWriteAt l → (G.ev r).isReadAt l →
      (G.ev w1).isSC → (G.ev r).isSC → G.sc w1 r → G.rf w2 r → w1 = w2 ∨ G.mo w1 w2

/-- Data-race freedom for a pair of ordinary (non-atomic) payload accesses to the same location
    where at least one is a write: they must be ordered by `hb`. -/
def PayloadOrdered {EvId Loc Val : Type} (G : ExecGraph EvId Loc Val) (e1 e2 : EvId) : Prop :=
  G.hb e1 e2 ∨ G.hb e2 e1

/--
  **Explicit Finite-Predecessor SC Premise (`FP_SC`, §7.3)**:
  In an infinite operational execution over `Nat`-indexed SC steps, every SC event has only
  finitely many SC predecessors — equivalently, for any fixed SC event `w`, any infinite
  sequence of SC events `seq : Nat → EvId` that are pairwise distinct eventually passes `w`
  in SC order (`∃ n, G.sc w (seq n)`).
  Keeping `FP_SC` as an explicit named predicate ensures infinite visibility is never
  silently conflated with finite-prefix coherence or GPU hardware scheduling.
-/
def FP_SC {EvId Loc Val : Type} (G : ExecGraph EvId Loc Val) : Prop :=
  ∀ (w : EvId) (seq : Nat → EvId),
    (G.ev w).isSC →
    (∀ n, (G.ev (seq n)).isSC) →
    (∀ m n, m ≠ n → seq m ≠ seq n) →
    ∃ n, G.sc w (seq n)

end B2.WeakMemory
