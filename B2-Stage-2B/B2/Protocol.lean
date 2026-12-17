/-
  B2 · Stage 2B · Layer 3: Compact Matching Construction (§4)
  Formalizes the general (R, S, T, f, B, P, d) shared-memory transition system
  with zero `sorry` and zero custom axioms:
    - Concrete §4 atomic objects: `root[q]`, `D[i]`, `A[t]`, `H[t]`, `desc[t]`, `owner[t]`.
    - Observational ghost fields for §5 invariants: `owed`, `heldSlot`, `heldDir`,
      `offerCommitted`, `offerSettled`, `offerDetached`, `rootInstalledBy`, `copying`.
    - Explicit transitions covering lease lifecycle, reader pin/unpin, manual slot
      acquire/release, designated direct path (§4/§5), and nondesignated offer
      & helper settlement protocol (§4).
-/
import B2.Arithmetic

namespace B2

/-- Parameters of a B2 §4 protocol instance. -/
structure ProtoConfig where
  R : Nat
  T : Nat
  f : Nat
  B : Nat
  P : Nat
  d : Nat
  hR : 1 ≤ R
  hT : 1 ≤ T
  hB : f + 1 ≤ B
  hP : f + 1 ≤ P
  hd : d ≤ B

namespace ProtoConfig

/-- Nonroot directory size `S = f + 1 + min(d, f) / T`. -/
def S (cfg : ProtoConfig) : Nat := spares cfg.f cfg.T cfg.d

/-- Total slot pool size `M = R + S = capacity R f T d`. -/
def M (cfg : ProtoConfig) : Nat := cfg.R + cfg.S

theorem M_eq_capacity (cfg : ProtoConfig) :
    cfg.M = capacity cfg.R cfg.f cfg.T cfg.d := by
  unfold M S
  exact (capacity_eq_roots_add_spares cfg.R cfg.f cfg.T cfg.d).symm

theorem S_pos (cfg : ProtoConfig) : 1 ≤ cfg.S := by
  unfold S spares; have := Nat.zero_le (Nat.min cfg.d cfg.f / cfg.T); omega

theorem M_ge_R (cfg : ProtoConfig) : cfg.R ≤ cfg.M := by
  unfold M; omega

end ProtoConfig

/-- Root comparison identity `(slot, tag)`. -/
abbrev RootPair (cfg : ProtoConfig) := Fin cfg.M × Fin cfg.T

/-- §4 Directory entry `D[i]`. -/
inductive DirEntry (P M : Nat) where
  | free (slot : Fin M)
  | busy
  | offer (issuer : Fin P) (label : Fin (P + 1))
  deriving DecidableEq, Repr

/-- §4 Announcement / lease record state `A[t]`. -/
inductive AState (M T : Nat) where
  | none
  | pin (x : Fin M)
  | keep (h : Fin M × Fin T)
  | prep (h : Fin M × Fin T)
  | staged (h : Fin M × Fin T)
  | armed (h : Fin M × Fin T)
  | canceled
  deriving DecidableEq, Repr

/-- §4 Offer descriptor `desc[t] = (q, h, j)`. -/
structure OfferDesc (cfg : ProtoConfig) where
  q : Fin cfg.R
  h : RootPair cfg
  j : Fin cfg.M
  deriving DecidableEq, Repr

/--
  Full state of the §4 protocol instance `cfg`.
  Separates concrete §4 atomic objects from observational ghost fields
  used in §5 safety proofs (slot conservation, settlement, freshness, exclusion).
-/
structure ProtoState (cfg : ProtoConfig) where
  -- Concrete §4 atomic objects
  root : Fin cfg.R → RootPair cfg
  D : Fin cfg.S → DirEntry cfg.P cfg.M
  A : Fin cfg.P → AState cfg.M cfg.T
  H : Fin cfg.P → Option (Fin cfg.P × Fin (cfg.P + 1))
  desc : Fin cfg.P → OfferDesc cfg
  owner : Fin cfg.P → Option (Fin cfg.B)
  -- Ghost fields. Some of these also occur in abstract guards.
  heldSlot : Fin cfg.P → Option (Fin cfg.M)
  heldDir : Fin cfg.P → Option (Fin cfg.S)
  owed : Fin cfg.S → Option (Fin cfg.M)
  offerCommitted : Fin cfg.P → Bool
  offerSettled : Fin cfg.P → Bool
  offerDetached : Fin cfg.P → Bool
  rootInstalledBy : Fin cfg.R → Option (Fin cfg.P)
  copying : Fin cfg.P → Option (Fin cfg.M)

/-- Predicate: `(x, b)` is currently expected by some lease record `A[t]` whose source
    is no longer live on its root (displaced expected identity — freshness hazard §5(4)). -/
def isDisplacedExpected {cfg : ProtoConfig} (s : ProtoState cfg)
    (q : Fin cfg.R) (cand : RootPair cfg) : Prop :=
  ∃ t : Fin cfg.P,
    match s.A t with
    | .keep h => h = cand ∧ h ≠ s.root q
    | .prep h => h = cand ∧ h ≠ s.root q
    | .staged h => h = cand ∧ h ≠ s.root q
    | .armed h => h = cand ∧ h ≠ s.root q
    | _ => False

/-- Predicate: `(j, b)` is clean for root `q` in state `s` (not a displaced expected identity). -/
def isCleanFor {cfg : ProtoConfig} (s : ProtoState cfg)
    (q : Fin cfg.R) (cand : RootPair cfg) : Prop :=
  ¬ isDisplacedExpected s q cand

/-- Predicate: helper label `l` for issuer `t` is absent from all helper witness cells `H[*]`. -/
def labelFresh {cfg : ProtoConfig} (s : ProtoState cfg)
    (t : Fin cfg.P) (l : Fin (cfg.P + 1)) : Prop :=
  ∀ u : Fin cfg.P, s.H u ≠ some (t, l)

/-- Initial state: roots hold slots `0 .. R-1` with tag `0`; directory holds `FREE(R + i)`. -/
def initState (cfg : ProtoConfig) : ProtoState cfg where
  root := fun q => (⟨q.val, Nat.lt_of_lt_of_le q.isLt cfg.M_ge_R⟩, ⟨0, cfg.hT⟩)
  D := fun i => DirEntry.free ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩
  A := fun _ => AState.none
  H := fun _ => none
  desc := fun _ => ⟨⟨0, cfg.hR⟩, (⟨0, Nat.lt_of_lt_of_le cfg.hR cfg.M_ge_R⟩, ⟨0, cfg.hT⟩),
                    ⟨0, Nat.lt_of_lt_of_le cfg.hR cfg.M_ge_R⟩⟩
  owner := fun _ => none
  heldSlot := fun _ => none
  heldDir := fun _ => none
  owed := fun i => some ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩
  offerCommitted := fun _ => false
  offerSettled := fun _ => true
  offerDetached := fun _ => false
  rootInstalledBy := fun _ => none
  copying := fun _ => none

/-- Functional update helper on `Fin n → α`. -/
def upd {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) : Fin n → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_self {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_ne {n : Nat} {α : Type} (f : Fin n → α) (k x : Fin n) (v : α)
    (h : x ≠ k) : upd f k v x = f x := by simp [upd, h]

/-- §4 Protocol Events. -/
inductive ProtoEvent (cfg : ProtoConfig) where
  | acquireLease (c : Fin cfg.B) (t : Fin cfg.P)
  | releaseLease (c : Fin cfg.B) (t : Fin cfg.P)
  | readerPin (t : Fin cfg.P) (q : Fin cfg.R)
  | readerUnpin (t : Fin cfg.P)
  | acquireManual (t : Fin cfg.P) (i : Fin cfg.S) (j : Fin cfg.M)
  | releaseManual (t : Fin cfg.P) (i : Fin cfg.S) (j : Fin cfg.M)
  | desBeginKeep (t : Fin cfg.P) (q : Fin cfg.R)
  | desStartCopy (t : Fin cfg.P)
  | desCommitDirect (t : Fin cfg.P) (q : Fin cfg.R) (i : Fin cfg.S) (j : Fin cfg.M) (b : Fin cfg.T)
  | desAbortKeep (t : Fin cfg.P)
  | offerPrep (t : Fin cfg.P) (q : Fin cfg.R)
  | offerStage (t : Fin cfg.P) (q : Fin cfg.R)
  | offerArm (t : Fin cfg.P) (i : Fin cfg.S) (l : Fin (cfg.P + 1))
  | offerCancelEarly (t : Fin cfg.P)
  | helperAdopt (u : Fin cfg.P) (t : Fin cfg.P) (i : Fin cfg.S) (l : Fin (cfg.P + 1))
  | offerCommitRoot (t : Fin cfg.P) (i : Fin cfg.S) (l : Fin (cfg.P + 1)) (b : Fin cfg.T)
  | helperSettle (u : Fin cfg.P) (t : Fin cfg.P) (i : Fin cfg.S) (l : Fin (cfg.P + 1))
  | helperClear (u : Fin cfg.P)
  | offerIssuerFinish (t : Fin cfg.P)
  deriving DecidableEq

/-- Predecessor settlement guard (§5(3)): before a fresh root CAS displaces `root[q]`,
    a previously installing lease must show settled. Reuse can make this stronger than occurrence-specific settlement. -/
def predecessorSettled {cfg : ProtoConfig} (s : ProtoState cfg) (q : Fin cfg.R) : Prop :=
  match s.rootInstalledBy q with
  | none => True
  | some tPrev => s.offerSettled tPrev = true

/--
  Small-step transition relation `Step cfg s e s'` for the §4 protocol.
  Several constructors combine instructions or assume abstract safety guards.
-/
inductive Step (cfg : ProtoConfig) : ProtoState cfg → ProtoEvent cfg → ProtoState cfg → Prop where

  /-- Client `c` acquires an unused lease record `t`. -/
  | acquireLease {s : ProtoState cfg} {c : Fin cfg.B} {t : Fin cfg.P}
      (hfree : s.owner t = none)
      (hAnone : s.A t = .none)
      (hNoSlot : s.heldSlot t = none)
      (hNoDir : s.heldDir t = none)
      (hNoCopy : s.copying t = none)
      (hSettled : s.offerSettled t = true) :
      Step cfg s (.acquireLease c t)
        { s with owner := upd s.owner t (some c) }

  /-- Client `c` releases an idle lease record `t`. -/
  | releaseLease {s : ProtoState cfg} {c : Fin cfg.B} {t : Fin cfg.P}
      (hown : s.owner t = some c)
      (hAnone : s.A t = .none)
      (hNoSlot : s.heldSlot t = none)
      (hNoDir : s.heldDir t = none)
      (hNoCopy : s.copying t = none)
      (hSettled : s.offerSettled t = true) :
      Step cfg s (.releaseLease c t)
        { s with owner := upd s.owner t none }

  /-- Reader pins the current slot of `root[q]` in `A[t]`. -/
  | readerPin {s : ProtoState cfg} {t : Fin cfg.P} {q : Fin cfg.R} {c : Fin cfg.B}
      (hown : s.owner t = some c)
      (hAnone : s.A t = .none)
      (hNoSlot : s.heldSlot t = none)
      (hNoDir : s.heldDir t = none) :
      Step cfg s (.readerPin t q)
        { s with A := upd s.A t (.pin (s.root q).1) }

  /-- Reader unpins `A[t] ← NONE`. -/
  | readerUnpin {s : ProtoState cfg} {t : Fin cfg.P} {x : Fin cfg.M}
      (hpin : s.A t = .pin x) :
      Step cfg s (.readerUnpin t)
        { s with A := upd s.A t .none }

  /-- Writer acquires a `FREE(j)` directory entry `D[i] ← BUSY`, taking manual ownership of `j`. -/
  | acquireManual {s : ProtoState cfg} {t : Fin cfg.P} {i : Fin cfg.S} {j : Fin cfg.M} {c : Fin cfg.B}
      (hown : s.owner t = some c)
      (hAnone : s.A t = .none)
      (hNoSlot : s.heldSlot t = none)
      (hNoDir : s.heldDir t = none)
      (hNoCopy : s.copying t = none)
      (hD : s.D i = .free j)
      (hOwed : s.owed i = some j)
      (hNotPinned : ∀ u : Fin cfg.P, s.A u ≠ .pin j)
      (hSettled : s.offerSettled t = true) :
      Step cfg s (.acquireManual t i j)
        { s with
          D := upd s.D i .busy
          owed := upd s.owed i none
          heldSlot := upd s.heldSlot t (some j)
          heldDir := upd s.heldDir t (some i) }

  /-- Writer releases its manual `BUSY` slot `j` back to `D[i] ← FREE(j)` (only when not copying). -/
  | releaseManual {s : ProtoState cfg} {t : Fin cfg.P} {i : Fin cfg.S} {j : Fin cfg.M}
      (hAnone : s.A t = .none)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hNoCopy : s.copying t = none)
      (hD : s.D i = .busy) :
      Step cfg s (.releaseManual t i j)
        { s with
          D := upd s.D i (.free j)
          owed := upd s.owed i (some j)
          heldSlot := upd s.heldSlot t none
          heldDir := upd s.heldDir t none }

  /-- Designated writer (`c.val < d`) publishes `A[t] ← KEEP (root[q])` while holding manual slot. -/
  | desBeginKeep {s : ProtoState cfg} {t : Fin cfg.P} {q : Fin cfg.R} {c : Fin cfg.B}
      {j : Fin cfg.M} {i : Fin cfg.S}
      (hown : s.owner t = some c)
      (hdes : c.val < cfg.d)
      (hAnone : s.A t = .none)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hD : s.D i = .busy) :
      Step cfg s (.desBeginKeep t q)
        { s with A := upd s.A t (.keep (s.root q)) }

  /-- Designated writer begins copying payload into its exclusively held manual slot `j`. -/
  | desStartCopy {s : ProtoState cfg} {t : Fin cfg.P} {h : RootPair cfg} {j : Fin cfg.M}
      (hkeep : s.A t = .keep h)
      (hSlot : s.heldSlot t = some j)
      (hNoCopy : s.copying t = none) :
      Step cfg s (.desStartCopy t)
        { s with copying := upd s.copying t (some j) }

  /-- Designated writer completes direct root CAS `root[q] : h → (j, b)` and returns old slot `h.1` to `D[i]`. -/
  | desCommitDirect {s : ProtoState cfg} {t : Fin cfg.P} {q : Fin cfg.R}
      {i : Fin cfg.S} {j : Fin cfg.M} {b : Fin cfg.T} {h : RootPair cfg}
      (hkeep : s.A t = .keep h)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hD : s.D i = .busy)
      (hroot : s.root q = h)
      (hpred : predecessorSettled s q)
      (hclean : isCleanFor s q (j, b)) :
      Step cfg s (.desCommitDirect t q i j b)
        { s with
          root := upd s.root q (j, b)
          rootInstalledBy := upd s.rootInstalledBy q none
          D := upd s.D i (.free h.1)
          owed := upd s.owed i (some h.1)
          A := upd s.A t .none
          heldSlot := upd s.heldSlot t none
          heldDir := upd s.heldDir t none
          copying := upd s.copying t none }

  /-- Designated writer aborts `KEEP` (e.g., after root changed) and returns to `A[t] = NONE` while keeping manual slot. -/
  | desAbortKeep {s : ProtoState cfg} {t : Fin cfg.P} {h : RootPair cfg}
      (hkeep : s.A t = .keep h) :
      Step cfg s (.desAbortKeep t)
        { s with
          A := upd s.A t .none
          copying := upd s.copying t none }

  /-- Nondesignated writer (`c.val ≥ d`) publishes `A[t] ← PREP (root[q])` and begins payload copy into `j`. -/
  | offerPrep {s : ProtoState cfg} {t : Fin cfg.P} {q : Fin cfg.R} {c : Fin cfg.B}
      {j : Fin cfg.M} {i : Fin cfg.S}
      (hown : s.owner t = some c)
      (hnondes : cfg.d ≤ c.val)
      (hAnone : s.A t = .none)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hD : s.D i = .busy)
      (hNoCopy : s.copying t = none)
      (hSettled : s.offerSettled t = true) :
      Step cfg s (.offerPrep t q)
        { s with
          A := upd s.A t (.prep (s.root q))
          copying := upd s.copying t (some j) }

  /-- Nondesignated writer finishes payload copy, writes `desc[t] ← (q, h, j)`, and publishes `A[t] ← STAGED h`. -/
  | offerStage {s : ProtoState cfg} {t : Fin cfg.P} {q : Fin cfg.R} {h : RootPair cfg}
      {j : Fin cfg.M} {i : Fin cfg.S}
      (hprep : s.A t = .prep h)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hD : s.D i = .busy) :
      Step cfg s (.offerStage t q)
        { s with
          A := upd s.A t (.staged h)
          desc := upd s.desc t ⟨q, h, j⟩
          copying := upd s.copying t none }

  /-- Nondesignated writer arms its offer with a fresh label `l` (absent from `H[*]`),
      transitioning `D[i] : BUSY → OFFER(t, l)` and relinquishing manual `BUSY` (`heldSlot ← none`, `owed[i] ← some j`). -/
  | offerArm {s : ProtoState cfg} {t : Fin cfg.P} {i : Fin cfg.S} {l : Fin (cfg.P + 1)}
      {h : RootPair cfg} {j : Fin cfg.M}
      (hstaged : s.A t = .staged h)
      (hSlot : s.heldSlot t = some j)
      (hDir : s.heldDir t = some i)
      (hD : s.D i = .busy)
      (hNoCopy : s.copying t = none)
      (hdesc_h : (s.desc t).h = h)
      (hdesc_j : (s.desc t).j = j)
      (hfresh : labelFresh s t l)
      (hSettled : s.offerSettled t = true) :
      Step cfg s (.offerArm t i l)
        { s with
          A := upd s.A t (.armed h)
          D := upd s.D i (.offer t l)
          owed := upd s.owed i (some j)
          heldSlot := upd s.heldSlot t none
          offerCommitted := upd s.offerCommitted t false
          offerSettled := upd s.offerSettled t false
          offerDetached := upd s.offerDetached t false }

  /-- Early cancellation (§4): a `PREP` or `STAGED` record can be canceled (`A[t] ← CANCELED`),
      stopping any active copy while leaving its manual slot `heldSlot` intact for release. -/
  | offerCancelEarly {s : ProtoState cfg} {t : Fin cfg.P} {h : RootPair cfg}
      (hearly : s.A t = .prep h ∨ s.A t = .staged h) :
      Step cfg s (.offerCancelEarly t)
        { s with
          A := upd s.A t .canceled
          copying := upd s.copying t none }

  /-- Helper `u` adopts a pending directory offer `D[i] = OFFER(t, l)` into `H[u] ← some (t, l)`. -/
  | helperAdopt {s : ProtoState cfg} {u t : Fin cfg.P} {i : Fin cfg.S} {l : Fin (cfg.P + 1)}
      (hD : s.D i = .offer t l) :
      Step cfg s (.helperAdopt u t i l)
        { s with H := upd s.H u (some (t, l)) }

  /-- Issuer-only publication (§4): only issuer `t` commits its own armed, non-detached
      offer `D[i] = OFFER(t, l)` on `root[q]`, atomically updating `root[q] : h → (j, b)`
      and transferring obligation `owed[i] : j → h.1`. Helpers never CAS `root[q]` and
      only settle `D[i]` via `helperSettle`. -/
  | offerCommitRoot {s : ProtoState cfg} {t : Fin cfg.P} {i : Fin cfg.S}
      {l : Fin (cfg.P + 1)} {b : Fin cfg.T} {h : RootPair cfg}
      (hD : s.D i = .offer t l)
      (hArmed : s.A t = .armed h)
      (hNotDet : s.offerDetached t = false)
      (hNotCom : s.offerCommitted t = false)
      (hNotSet : s.offerSettled t = false)
      (hDescH : (s.desc t).h = h)
      (hRoot : s.root (s.desc t).q = h)
      (hOwed : s.owed i = some (s.desc t).j)
      (hpred : predecessorSettled s (s.desc t).q)
      (hclean : isCleanFor s (s.desc t).q ((s.desc t).j, b)) :
      Step cfg s (.offerCommitRoot t i l b)
        { s with
          root := upd s.root (s.desc t).q ((s.desc t).j, b)
          rootInstalledBy := upd s.rootInstalledBy (s.desc t).q (some t)
          owed := upd s.owed i (some h.1)
          offerCommitted := upd s.offerCommitted t true }

  /-- Helper `u` settles `D[i] = OFFER(t, l)` to `FREE(x)` where `x = owed[i]`:
      either the offer already committed (`x = h.1`), or `root[q] ≠ h` so the offer fails/detaches (`x = j`). -/
  | helperSettle {s : ProtoState cfg} {u t : Fin cfg.P} {i : Fin cfg.S}
      {l : Fin (cfg.P + 1)} {x : Fin cfg.M}
      (hH : s.H u = some (t, l))
      (hD : s.D i = .offer t l)
      (hOwed : s.owed i = some x)
      (hReady : s.offerCommitted t = true ∨ s.root (s.desc t).q ≠ (s.desc t).h) :
      Step cfg s (.helperSettle u t i l)
        { s with
          D := upd s.D i (.free x)
          H := upd s.H u none
          heldDir := upd s.heldDir t none
          offerSettled := upd s.offerSettled t true
          offerDetached := upd s.offerDetached t (!s.offerCommitted t) }

  /-- Helper `u` clears its witness cell `H[u] ← none`. -/
  | helperClear {s : ProtoState cfg} {u : Fin cfg.P} :
      Step cfg s (.helperClear u)
        { s with H := upd s.H u none }

  /-- Issuer `t` clears `A[t] ← NONE` once its offer has settled (`offerSettled t = true`) or been canceled (`A[t] = CANCELED`). -/
  | offerIssuerFinish {s : ProtoState cfg} {t : Fin cfg.P}
      (hDone : (∃ h, s.A t = .armed h ∧ s.offerSettled t = true) ∨ s.A t = .canceled) :
      Step cfg s (.offerIssuerFinish t)
        { s with A := upd s.A t .none }

/-- Reachability from `initState cfg` in zero or more steps. -/
inductive Reachable (cfg : ProtoConfig) : ProtoState cfg → Prop where
  | init : Reachable cfg (initState cfg)
  | step {s s' : ProtoState cfg} {e : ProtoEvent cfg} :
      Reachable cfg s → Step cfg s e s' → Reachable cfg s'

end B2
