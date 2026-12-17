/-
  Offer scans and validated helper protection.
  The two cursors sample announcements and helper records one peer at a time.
  The model includes arming and adoption of offers. It omits the committing
  CAS and directory settlement. Its exclusion lemmas are local to this model.
-/
import B2.RetentionConcrete

namespace B2

/-- Concrete announcement for the full nondesignated offer protocol. -/
inductive OffAnn (M T : Nat) where
  | none
  | pin (x : Fin M)
  | keep (h : Fin M × Fin T)
  | prep (h : Fin M × Fin T)
  | staged (h : Fin M × Fin T)
  | armed (h : Fin M × Fin T)
  | canceled
  deriving DecidableEq, Repr

/-- Concrete directory entry for the offer protocol. -/
inductive OffDir (P M : Nat) where
  | free (j : Fin M)
  | busy
  | offer (issuer : Fin P) (label : Fin (P + 1))
  deriving DecidableEq, Repr

/-- Per-lease local scan state while holding a claimed directory entry (`D[dirIdx] = busy`). -/
structure OffScan (cfg : ProtoConfig) where
  dirIdx : Fin cfg.S
  target : Fin cfg.M
  cursorA : Nat
  hcursorA : cursorA ≤ cfg.P
  cursorH : Nat
  hcursorH : cursorH ≤ cfg.P
  exclTag : Fin cfg.T → Bool
  exclLab : Fin (cfg.P + 1) → Bool
  written : Bool

/-- Concrete state of the step-by-step offer protocol. -/
structure OffState (cfg : ProtoConfig) where
  root : Fin cfg.R → Fin cfg.M × Fin cfg.T
  D : Fin cfg.S → OffDir cfg.P cfg.M
  A : Fin cfg.P → OffAnn cfg.M cfg.T
  H : Fin cfg.P → Option (Fin cfg.P × Fin (cfg.P + 1))
  scan : Fin cfg.P → Option (OffScan cfg)
  owed : Fin cfg.S → Fin cfg.M

/-- Initial concrete offer-protocol state. -/
def offInit (cfg : ProtoConfig) : OffState cfg where
  root q := (⟨q.val, Nat.lt_of_lt_of_le q.isLt cfg.M_ge_R⟩, ⟨0, cfg.hT⟩)
  D i := .free ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩
  A _ := .none
  H _ := none
  scan _ := none
  owed i := ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩

/-- Concrete atomic transitions for the nondesignated offer protocol (NO global oracle guards). -/
inductive OffStep (cfg : ProtoConfig) : OffState cfg → OffState cfg → Prop where
  /-- 1. Validate root `q` and publish `pin (root q).1`. -/
  | validatePin (s : OffState cfg) (t : Fin cfg.P) (q : Fin cfg.R)
      (hIdle : s.A t = .none)
      (hNoScan : s.scan t = none) :
      OffStep cfg s
        { s with A := fupd s.A t (.pin (s.root q).1) }

  /-- 2. Switch validated `pin x` to `keep (x, b)` or `prep (x, b)` while `root q = (x, b)`. -/
  | switchToKeep (s : OffState cfg) (t : Fin cfg.P) (q : Fin cfg.R) (x : Fin cfg.M) (b : Fin cfg.T)
      (hPin : s.A t = .pin x)
      (hNoScan : s.scan t = none)
      (hRoot : s.root q = (x, b)) :
      OffStep cfg s
        { s with A := fupd s.A t (.keep (x, b)) }

  | switchToPrep (s : OffState cfg) (t : Fin cfg.P) (q : Fin cfg.R) (x : Fin cfg.M) (b : Fin cfg.T)
      (hPin : s.A t = .pin x)
      (hNoScan : s.scan t = none)
      (hRoot : s.root q = (x, b)) :
      OffStep cfg s
        { s with A := fupd s.A t (.prep (x, b)) }

  /-- 3. Claim a free directory entry `D[i] = free j` (when `t` has no outstanding offer in `D`). -/
  | claimFree (s : OffState cfg) (t : Fin cfg.P) (i : Fin cfg.S) (j : Fin cfg.M)
      (hNoScan : s.scan t = none)
      (hNoOffer : ∀ idx lbl, s.D idx ≠ .offer t lbl)
      (hFree : s.D i = .free j) :
      OffStep cfg s
        { s with
          D := fupd s.D i .busy
          scan := fupd s.scan t (some {
            dirIdx := i
            target := j
            cursorA := 0
            hcursorA := Nat.zero_le _
            cursorH := 0
            hcursorH := Nat.zero_le _
            exclTag := fun _ => false
            exclLab := fun _ => false
            written := false
          }) }

  /-- 4. Scan ONE peer announcement `A[cursorA]` (single atomic read; rejects pins, records keep/armed tags). -/
  | scanPeerA (s : OffState cfg) (t : Fin cfg.P) (sc : OffScan cfg)
      (hScan : s.scan t = some sc)
      (hLt : sc.cursorA < cfg.P)
      (hNotPin : s.A ⟨sc.cursorA, hLt⟩ ≠ .pin sc.target) :
      OffStep cfg s
        { s with
          scan := fupd s.scan t (some {
            sc with
            cursorA := sc.cursorA + 1
            hcursorA := hLt
            exclTag :=
              match s.A ⟨sc.cursorA, hLt⟩ with
              | .keep (x, c) =>
                  if x = sc.target then fun tag => sc.exclTag tag || decide (tag = c)
                  else sc.exclTag
              | .armed (x, c) =>
                  if x = sc.target then fun tag => sc.exclTag tag || decide (tag = c)
                  else sc.exclTag
              | _ => sc.exclTag
          }) }

  /-- 5. Scan ONE helper protection `H[cursorH]` (single atomic read; records protected labels for `t`). -/
  | scanPeerH (s : OffState cfg) (t : Fin cfg.P) (sc : OffScan cfg)
      (hScan : s.scan t = some sc)
      (hLt : sc.cursorH < cfg.P) :
      OffStep cfg s
        { s with
          scan := fupd s.scan t (some {
            sc with
            cursorH := sc.cursorH + 1
            hcursorH := hLt
            exclLab :=
              match s.H ⟨sc.cursorH, hLt⟩ with
              | some (iss, l) =>
                  if iss = t then fun lab => sc.exclLab lab || decide (lab = l)
                  else sc.exclLab
              | none => sc.exclLab
          }) }

  /-- 6. Cancel a peer's `prep`/`staged` announcement (preserves `scannedNoPin`/`scannedNoKeepArmed`). -/
  | cancelPeer (s : OffState cfg) (u : Fin cfg.P) (h : Fin cfg.M × Fin cfg.T)
      (hPrepOrStaged : s.A u = .prep h ∨ s.A u = .staged h) :
      OffStep cfg s
        { s with A := fupd s.A u .canceled }

  /-- 7. Stage & post offer `D[dirIdx] := offer t l` after concrete scans finish (NO global oracle guards). -/
  | postOffer (s : OffState cfg) (t : Fin cfg.P) (sc : OffScan cfg)
      (h : Fin cfg.M × Fin cfg.T) (l : Fin (cfg.P + 1))
      (hScan : s.scan t = some sc)
      (hDoneA : sc.cursorA = cfg.P)
      (hDoneH : sc.cursorH = cfg.P)
      (hLabFree : sc.exclLab l = false)
      (hPrep : s.A t = .prep h) :
      OffStep cfg s
        { s with
          A := fupd s.A t (.staged h)
          D := fupd s.D sc.dirIdx (.offer t l)
          scan := fupd s.scan t none }

  /-- 8. Arm a staged offer (only while `root q = h` so `h.1` is live, never a claimed nonroot). -/
  | armOffer (s : OffState cfg) (t : Fin cfg.P) (q : Fin cfg.R) (h : Fin cfg.M × Fin cfg.T)
      (hStaged : s.A t = .staged h)
      (hRoot : s.root q = h) :
      OffStep cfg s
        { s with A := fupd s.A t (.armed h) }

  /-- 9. Helper adopts and validates an active offer `D[i] = offer iss l` (first recheck passes!). -/
  | helperAdopt (s : OffState cfg) (u : Fin cfg.P) (i : Fin cfg.S)
      (iss : Fin cfg.P) (l : Fin (cfg.P + 1))
      (hOff : s.D i = .offer iss l) :
      OffStep cfg s
        { s with H := fupd s.H u (some (iss, l)) }

  /-- 10. Helper clears its protection `H[u] := none`. -/
  | helperClear (s : OffState cfg) (u : Fin cfg.P) :
      OffStep cfg s
        { s with H := fupd s.H u none }

  /-- 11. Abort/release a claimed directory entry back to `free sc.target`. -/
  | abortClaim (s : OffState cfg) (t : Fin cfg.P) (sc : OffScan cfg)
      (hScan : s.scan t = some sc) :
      OffStep cfg s
        { s with
          D := fupd s.D sc.dirIdx (.free sc.target)
          scan := fupd s.scan t none }

  /-- 12. Clear an announcement when idle of any scan. -/
  | clearAnn (s : OffState cfg) (t : Fin cfg.P)
      (hNoScan : s.scan t = none) :
      OffStep cfg s
        { s with A := fupd s.A t .none }

/-- Reachability in the concrete offer transition system. -/
inductive OffReachable (cfg : ProtoConfig) : OffState cfg → Prop where
  | init : OffReachable cfg (offInit cfg)
  | step {s s'} : OffReachable cfg s → OffStep cfg s s' → OffReachable cfg s'

/-- Inductive invariant of the concrete nondesignated offer protocol. -/
structure OfferConcreteInv (cfg : ProtoConfig) (s : OffState cfg) : Prop where
  rootsInj : ∀ q1 q2, (s.root q1).1 = (s.root q2).1 → q1 = q2
  owedInj : ∀ i1 i2, s.owed i1 = s.owed i2 → i1 = i2
  rootOwedDisj : ∀ q i, (s.root q).1 ≠ s.owed i
  freeEqOwed : ∀ i j, s.D i = .free j → s.owed i = j
  scanOwns : ∀ t sc, s.scan t = some sc →
    s.D sc.dirIdx = .busy ∧ s.owed sc.dirIdx = sc.target ∧
    (∀ idx lbl, s.D idx ≠ .offer t lbl)
  scanUnique : ∀ t1 t2 sc1 sc2,
    s.scan t1 = some sc1 → s.scan t2 = some sc2 →
    sc1.dirIdx = sc2.dirIdx → t1 = t2
  /-- Concrete A-scan invariant 1: no already-scanned peer `u < cursorA` pins `target`. -/
  scannedNoPin : ∀ t sc, s.scan t = some sc →
    ∀ u : Fin cfg.P, u.val < sc.cursorA → s.A u ≠ .pin sc.target
  /-- Concrete A-scan invariant 2: no already-scanned peer `u < cursorA` holds `keep` or `armed`
      on `(target, c)` for any unexcluded tag `c`. -/
  scannedNoKeepArmed : ∀ t sc, s.scan t = some sc →
    ∀ u : Fin cfg.P, u.val < sc.cursorA →
    ∀ c : Fin cfg.T, sc.exclTag c = false →
    s.A u ≠ .keep (sc.target, c) ∧ s.A u ≠ .armed (sc.target, c)
  /-- Concrete H-scan invariant 3: no already-scanned helper `u < cursorH` holds a validated
      protection `H[u] = some (t, l)` for any unexcluded label `l`. -/
  scannedNoHelperLab : ∀ t sc, s.scan t = some sc →
    ∀ u : Fin cfg.P, u.val < sc.cursorH →
    ∀ l : Fin (cfg.P + 1), sc.exclLab l = false →
    s.H u ≠ some (t, l)

theorem OfferConcreteInv.scan_target_nonroot {cfg : ProtoConfig} {s : OffState cfg}
    (hInv : OfferConcreteInv cfg s) {t : Fin cfg.P} {sc : OffScan cfg}
    (hSc : s.scan t = some sc) (q : Fin cfg.R) :
    (s.root q).1 ≠ sc.target := by
  have hOw := (hInv.scanOwns t sc hSc).2.1
  rw [← hOw]
  exact hInv.rootOwedDisj q sc.dirIdx

theorem offerConcreteInv_init (cfg : ProtoConfig) : OfferConcreteInv cfg (offInit cfg) where
  rootsInj q1 q2 h := by
    simp only [offInit] at h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  owedInj i1 i2 h := by
    simp only [offInit] at h
    have hv := congrArg Fin.val h; simp at hv; exact Fin.ext hv
  rootOwedDisj q i h := by
    simp only [offInit] at h
    have hv := congrArg Fin.val h; simp at hv; have := q.isLt; omega
  freeEqOwed i j h := by simp only [offInit, OffDir.free.injEq] at h; exact h
  scanOwns _ _ h := by simp [offInit] at h
  scanUnique _ _ _ _ h := by simp [offInit] at h
  scannedNoPin _ _ h := by simp [offInit] at h
  scannedNoKeepArmed _ _ h := by simp [offInit] at h
  scannedNoHelperLab _ _ h := by simp [offInit] at h

theorem offerConcreteInv_step {cfg : ProtoConfig} {s s' : OffState cfg}
    (hInv : OfferConcreteInv cfg s) (hStep : OffStep cfg s s') : OfferConcreteInv cfg s' := by
  cases hStep with
  | validatePin t q hIdle hNoScan =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc hSc u hu hEq
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd] at hEq
        exact hInv.scan_target_nonroot hSc q hEq
      · simp [fupd, hut] at hEq; exact hInv.scannedNoPin t' sc hSc u hu hEq
    · intro t' sc hSc u hu c hExcl
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc hSc u hu c hExcl

  | switchToKeep t q x b hPin hNoScan hRoot =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc hSc u hu
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoPin t' sc hSc u hu
    · intro t' sc hSc u hu c hExcl
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
        intro hx _
        have hnr := hInv.scan_target_nonroot hSc q
        rw [hRoot] at hnr; exact hnr hx
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc hSc u hu c hExcl

  | switchToPrep t q x b hPin hNoScan hRoot =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc hSc u hu
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoPin t' sc hSc u hu
    · intro t' sc hSc u hu c hExcl
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc hSc u hu c hExcl

  | claimFree t i j hNoScan hNoOffer hFree =>
    have hOwedJ : s.owed i = j := hInv.freeEqOwed i j hFree
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj,
      freeEqOwed := ?_, scanOwns := ?_, scanUnique := ?_,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_, scannedNoHelperLab := ?_
    }
    · intro i' j' hF'
      by_cases hi : i' = i
      · rcases hi with rfl; simp [fupd] at hF'
      · simp [fupd, hi] at hF'; exact hInv.freeEqOwed i' j' hF'
    · intro t' sc hSc
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc
        refine ⟨by simp [fupd], hOwedJ, ?_⟩
        intro idx lbl
        by_cases hidx : idx = i
        · rcases hidx with rfl; simp [fupd]
        · simp [fupd, hidx]; exact hNoOffer idx lbl
      · simp [fupd, ht] at hSc
        have ⟨hB, hO, hNO⟩ := hInv.scanOwns t' sc hSc
        have hNe : sc.dirIdx ≠ i := by intro he; rw [he, hFree] at hB; cases hB
        refine ⟨by simp [fupd, hNe, hB], hO, ?_⟩
        intro idx lbl
        by_cases hidx : idx = i
        · rcases hidx with rfl; simp [fupd]
        · simp [fupd, hidx]; exact hNO idx lbl
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl; simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2
        have hB2 := (hInv.scanOwns t2 sc2 h2).1
        rw [← hDir, hFree] at hB2; cases hB2
      · rcases h2t.symm with rfl; simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1
        have hB1 := (hInv.scanOwns t1 sc1 h1).1
        rw [hDir, hFree] at hB1; cases hB1
      · simp [fupd, h1t] at h1; simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc hSc u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc; dsimp at hu; omega
      · simp [fupd, ht] at hSc; exact hInv.scannedNoPin t' sc hSc u hu
    · intro t' sc hSc u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc; dsimp at hu; omega
      · simp [fupd, ht] at hSc; exact hInv.scannedNoKeepArmed t' sc hSc u hu c hExcl
    · intro t' sc hSc u hu l hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc; dsimp at hu; omega
      · simp [fupd, ht] at hSc; exact hInv.scannedNoHelperLab t' sc hSc u hu l hExcl

  | scanPeerA t sc hScan hLt hNotPin =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := ?_, scanUnique := ?_,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_, scannedNoHelperLab := ?_
    }
    · intro t' sc' hSc'
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'; exact hInv.scanOwns t sc hScan
      · simp [fupd, ht] at hSc'; exact hInv.scanOwns t' sc' hSc'
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl; simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2; exact hInv.scanUnique t t2 sc sc2 hScan h2 hDir
      · rcases h2t.symm with rfl; simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1; exact hInv.scanUnique t1 t sc1 sc h1 hScan hDir
      · simp [fupd, h1t] at h1; simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        by_cases hEqCur : u.val = sc.cursorA
        · have huEq : u = ⟨sc.cursorA, hLt⟩ := Fin.ext hEqCur
          rw [huEq]; exact hNotPin
        · have huLt : u.val < sc.cursorA := by dsimp at hu; omega
          exact hInv.scannedNoPin t sc hScan u huLt
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        by_cases hEqCur : u.val = sc.cursorA
        · have huEq : u = ⟨sc.cursorA, hLt⟩ := Fin.ext hEqCur
          rw [huEq]
          constructor
          · intro hEq; dsimp at hExcl; rw [hEq] at hExcl; simp at hExcl
          · intro hEq; dsimp at hExcl; rw [hEq] at hExcl; simp at hExcl
        · have huLt : u.val < sc.cursorA := by dsimp at hu; omega
          have hExclOld : sc.exclTag c = false := by
            dsimp at hExcl
            cases hAu : s.A ⟨sc.cursorA, hLt⟩ with
            | keep p =>
              rw [hAu] at hExcl
              by_cases hp : p.1 = sc.target
              · simp [hp] at hExcl; exact hExcl.1
              · simp [hp] at hExcl; exact hExcl
            | armed p =>
              rw [hAu] at hExcl
              by_cases hp : p.1 = sc.target
              · simp [hp] at hExcl; exact hExcl.1
              · simp [hp] at hExcl; exact hExcl
            | _ => rw [hAu] at hExcl; exact hExcl
          exact hInv.scannedNoKeepArmed t sc hScan u huLt c hExclOld
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoKeepArmed t' sc' hSc' u hu c hExcl
    · intro t' sc' hSc' u hu l hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scannedNoHelperLab t sc hScan u hu l hExcl
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoHelperLab t' sc' hSc' u hu l hExcl

  | scanPeerH t sc hScan hLt =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := ?_, scanUnique := ?_,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_, scannedNoHelperLab := ?_
    }
    · intro t' sc' hSc'
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'; exact hInv.scanOwns t sc hScan
      · simp [fupd, ht] at hSc'; exact hInv.scanOwns t' sc' hSc'
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl; simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2; exact hInv.scanUnique t t2 sc sc2 hScan h2 hDir
      · rcases h2t.symm with rfl; simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1; exact hInv.scanUnique t1 t sc1 sc h1 hScan hDir
      · simp [fupd, h1t] at h1; simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scannedNoPin t sc hScan u hu
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scannedNoKeepArmed t sc hScan u hu c hExcl
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoKeepArmed t' sc' hSc' u hu c hExcl
    · intro t' sc' hSc' u hu l hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        by_cases hEqCur : u.val = sc.cursorH
        · have huEq : u = ⟨sc.cursorH, hLt⟩ := Fin.ext hEqCur
          rw [huEq]
          intro hHEq; dsimp at hExcl; rw [hHEq] at hExcl; simp at hExcl
        · have huLt : u.val < sc.cursorH := by dsimp at hu; omega
          have hExclOld : sc.exclLab l = false := by
            dsimp at hExcl
            cases hHu : s.H ⟨sc.cursorH, hLt⟩ with
            | none => rw [hHu] at hExcl; exact hExcl
            | some p =>
              rw [hHu] at hExcl
              by_cases hp : p.1 = t
              · simp [hp] at hExcl; exact hExcl.1
              · simp [hp] at hExcl; exact hExcl
          exact hInv.scannedNoHelperLab t sc hScan u huLt l hExclOld
      · simp [fupd, ht] at hSc'; exact hInv.scannedNoHelperLab t' sc' hSc' u hu l hExcl

  | cancelPeer u h hPrepOrStaged =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc hSc w hw
      by_cases hwu : w = u
      · rcases hwu with rfl; simp [fupd]
      · simp [fupd, hwu]; exact hInv.scannedNoPin t' sc hSc w hw
    · intro t' sc hSc w hw c hExcl
      by_cases hwu : w = u
      · rcases hwu with rfl; simp [fupd]
      · simp [fupd, hwu]; exact hInv.scannedNoKeepArmed t' sc hSc w hw c hExcl

  | postOffer t sc h l hScan hDoneA hDoneH hLabFree hPrep =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj,
      freeEqOwed := ?_, scanOwns := ?_, scanUnique := ?_,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_, scannedNoHelperLab := ?_
    }
    · intro i' j' hF'
      by_cases hi : i' = sc.dirIdx
      · rcases hi with rfl; simp [fupd] at hF'
      · simp [fupd, hi] at hF'; exact hInv.freeEqOwed i' j' hF'
    · intro t' sc' hSc'
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      have ⟨hB, hO, hNO⟩ := hInv.scanOwns t' sc' hSc'
      have hNe : sc'.dirIdx ≠ sc.dirIdx := by
        intro he; exact ht (hInv.scanUnique t' t sc' sc hSc' hScan he)
      refine ⟨by simp [fupd, hNe, hB], hO, ?_⟩
      intro idx lbl
      by_cases hidx : idx = sc.dirIdx
      · rcases hidx with rfl; simp [fupd]; intro hEq _; exact ht hEq.symm
      · simp [fupd, hidx]; exact hNO idx lbl
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      have h1t : t1 ≠ t := by intro he; rcases he with rfl; simp [fupd] at h1
      have h2t : t2 ≠ t := by intro he; rcases he with rfl; simp [fupd] at h2
      simp [fupd, h1t] at h1; simp [fupd, h2t] at h2
      exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc' hSc' u hu c hExcl
    · intro t' sc' hSc' u hu lbl hExcl
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      exact hInv.scannedNoHelperLab t' sc' hSc' u hu lbl hExcl

  | armOffer t q h hStaged hRoot =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc hSc u hu
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoPin t' sc hSc u hu
    · intro t' sc hSc u hu c hExcl
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
        intro hEq
        have hnr := hInv.scan_target_nonroot hSc q
        rw [hRoot] at hnr; exact hnr (congrArg Prod.fst hEq)
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc hSc u hu c hExcl

  | helperAdopt u i iss l hOff =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoPin := hInv.scannedNoPin, scannedNoKeepArmed := hInv.scannedNoKeepArmed,
      scannedNoHelperLab := ?_
    }
    · intro t' sc hSc w hw lbl hExcl
      by_cases hwu : w = u
      · rcases hwu with rfl; simp [fupd]
        intro hIss _
        have hNoOff := (hInv.scanOwns t' sc hSc).2.2 i l
        rw [hIss] at hOff
        exact hNoOff hOff
      · simp [fupd, hwu]; exact hInv.scannedNoHelperLab t' sc hSc w hw lbl hExcl

  | helperClear u =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoPin := hInv.scannedNoPin, scannedNoKeepArmed := hInv.scannedNoKeepArmed,
      scannedNoHelperLab := ?_
    }
    · intro t' sc hSc w hw lbl hExcl
      by_cases hwu : w = u
      · rcases hwu with rfl; simp [fupd]
      · simp [fupd, hwu]; exact hInv.scannedNoHelperLab t' sc hSc w hw lbl hExcl

  | abortClaim t sc hScan =>
    have hOwSc : s.owed sc.dirIdx = sc.target := (hInv.scanOwns t sc hScan).2.1
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj,
      freeEqOwed := ?_, scanOwns := ?_, scanUnique := ?_,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_, scannedNoHelperLab := ?_
    }
    · intro i' j' hF'
      by_cases hi : i' = sc.dirIdx
      · rcases hi with rfl; simp [fupd] at hF'; rw [← hF']; exact hOwSc
      · simp [fupd, hi] at hF'; exact hInv.freeEqOwed i' j' hF'
    · intro t' sc' hSc'
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      have ⟨hB, hO, hNO⟩ := hInv.scanOwns t' sc' hSc'
      have hNe : sc'.dirIdx ≠ sc.dirIdx := by
        intro he; exact ht (hInv.scanUnique t' t sc' sc hSc' hScan he)
      refine ⟨by simp [fupd, hNe, hB], hO, ?_⟩
      intro idx lbl
      by_cases hidx : idx = sc.dirIdx
      · rcases hidx with rfl; simp [fupd]
      · simp [fupd, hidx]; exact hNO idx lbl
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      have h1t : t1 ≠ t := by intro he; rcases he with rfl; simp [fupd] at h1
      have h2t : t2 ≠ t := by intro he; rcases he with rfl; simp [fupd] at h2
      simp [fupd, h1t] at h1; simp [fupd, h2t] at h2
      exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'; exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'; exact hInv.scannedNoKeepArmed t' sc' hSc' u hu c hExcl
    · intro t' sc' hSc' u hu l hExcl
      have ht : t' ≠ t := by intro he; rcases he with rfl; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'; exact hInv.scannedNoHelperLab t' sc' hSc' u hu l hExcl

  | clearAnn t hNoScan =>
    refine {
      rootsInj := hInv.rootsInj, owedInj := hInv.owedInj,
      rootOwedDisj := hInv.rootOwedDisj, freeEqOwed := hInv.freeEqOwed,
      scanOwns := hInv.scanOwns, scanUnique := hInv.scanUnique,
      scannedNoHelperLab := hInv.scannedNoHelperLab,
      scannedNoPin := ?_, scannedNoKeepArmed := ?_
    }
    · intro t' sc' hSc' u hu
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases hut : u = t
      · rcases hut with rfl; simp [fupd]
      · simp [fupd, hut]; exact hInv.scannedNoKeepArmed t' sc' hSc' u hu c hExcl

theorem offReachable_concreteInv {cfg : ProtoConfig} {s : OffState cfg}
    (hr : OffReachable cfg s) : OfferConcreteInv cfg s := by
  induction hr with
  | init => exact offerConcreteInv_init cfg
  | step _ hStep ih => exact offerConcreteInv_step ih hStep

/--
  **Theorem (Concrete Offer Payload Exclusion — Discharged Without Guard)**:
  Upon completing the one-by-one `A`-scan (`sc.cursorA = cfg.P`), no peer pins `sc.target`.
-/
theorem concrete_offer_payload_exclusion {cfg : ProtoConfig} {s : OffState cfg}
    (hr : OffReachable cfg s) {t : Fin cfg.P} {sc : OffScan cfg}
    (hSc : s.scan t = some sc) (hDoneA : sc.cursorA = cfg.P) :
    ∀ u : Fin cfg.P, s.A u ≠ .pin sc.target := by
  intro u
  exact (offReachable_concreteInv hr).scannedNoPin t sc hSc u (by rw [hDoneA]; exact u.isLt)

/--
  **Theorem (Concrete Offer Clean-Target Guard Discharged)**:
  Upon completing the one-by-one `A`-scan (`sc.cursorA = cfg.P`) with unexcluded tag `b'`,
  no peer holds `keep (sc.target, b')` or `armed (sc.target, b')`.
-/
theorem concrete_offer_clean_target {cfg : ProtoConfig} {s : OffState cfg}
    (hr : OffReachable cfg s) {t : Fin cfg.P} {sc : OffScan cfg}
    (hSc : s.scan t = some sc) (hDoneA : sc.cursorA = cfg.P)
    {b' : Fin cfg.T} (hTagFree : sc.exclTag b' = false) :
    ∀ u : Fin cfg.P, s.A u ≠ .keep (sc.target, b') ∧ s.A u ≠ .armed (sc.target, b') := by
  intro u
  exact (offReachable_concreteInv hr).scannedNoKeepArmed t sc hSc u
    (by rw [hDoneA]; exact u.isLt) b' hTagFree

/--
  **Theorem (Concrete Offer-Name Reuse Freedom — Discharged Without Guard)**:
  Upon completing the one-by-one `H`-scan (`sc.cursorH = cfg.P`) with unexcluded label `l`,
  no helper holds a validated protection `H[u] = some (t, l)` when `t` posts `offer t l`.
-/
theorem concrete_offer_label_fresh {cfg : ProtoConfig} {s : OffState cfg}
    (hr : OffReachable cfg s) {t : Fin cfg.P} {sc : OffScan cfg}
    (hSc : s.scan t = some sc) (hDoneH : sc.cursorH = cfg.P)
    {l : Fin (cfg.P + 1)} (hLabFree : sc.exclLab l = false) :
    ∀ u : Fin cfg.P, s.H u ≠ some (t, l) := by
  intro u
  exact (offReachable_concreteInv hr).scannedNoHelperLab t sc hSc u
    (by rw [hDoneH]; exact u.isLt) l hLabFree

end B2
