/-
  B2 · Stage 2B · Retention scan model
  Models a retention protocol (d ≥ f, no offers/helpers)
  that scans peer leases ONE atomic read at a time (cursor k = 0 .. P) with ZERO
  global oracle guards (`∀ u, A u ≠ pin j` or `isCleanFor` are NOT transition guards).
  Instead, we prove by induction on reachable concrete traces that:
    1. While a writer holds a claimed directory entry for slot `j`, `j` stays nonroot.
    2. Because `j` stays nonroot, no already-scanned peer `u < k` can acquire a new
       validated `pin j` or `keep (j, c)` after being scanned.
    3. Upon completing the scan (`k = P`) with unexcluded tag `b'`, both payload
       exclusion (`∀ u, A u ≠ pin j`) and the abstract clean-target guard
       (`∀ u, A u ≠ keep (j, b')`) hold within this model, discharging its
       abstract guard without assumption.
-/
import B2.Protocol

namespace B2

/-- Pure Lean 4 point-update helper (no Mathlib dependency). -/
@[simp] def fupd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Concrete announcement for the retention-only protocol. -/
inductive RetAnn (M T : Nat) where
  | none
  | pin (x : Fin M)
  | keep (h : Fin M × Fin T)
  deriving DecidableEq, Repr

/-- Concrete directory entry for the retention-only protocol. -/
inductive RetDir (M : Nat) where
  | free (j : Fin M)
  | busy
  deriving DecidableEq, Repr

/-- Per-lease local scan state while holding a claimed directory entry. -/
structure ScanState (cfg : ProtoConfig) where
  dirIdx : Fin cfg.S
  target : Fin cfg.M
  cursor : Nat
  hcursor : cursor ≤ cfg.P
  excl : Fin cfg.T → Bool
  written : Bool

/-- Concrete state of the step-by-step retention-only protocol. -/
structure RetState (cfg : ProtoConfig) where
  root : Fin cfg.R → Fin cfg.M × Fin cfg.T
  D : Fin cfg.S → RetDir cfg.M
  A : Fin cfg.P → RetAnn cfg.M cfg.T
  scan : Fin cfg.P → Option (ScanState cfg)
  /-- Ghost: unique slot owed by each directory entry (for conservation proof). -/
  owed : Fin cfg.S → Fin cfg.M
  /-- Ghost: monotonic root publication version counter (for freshness). -/
  ver : Fin cfg.R → Nat
  /-- Ghost: root version observed by lease `t` at validation. -/
  valVer : Fin cfg.P → Option (Fin cfg.R × Nat)

/-- Initial concrete state: roots occupy `0 .. R-1`, directory entries occupy `R .. M-1`. -/
def retInit (cfg : ProtoConfig) : RetState cfg where
  root q := (⟨q.val, Nat.lt_of_lt_of_le q.isLt cfg.M_ge_R⟩, ⟨0, cfg.hT⟩)
  D i := .free ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩
  A _ := .none
  scan _ := none
  owed i := ⟨cfg.R + i.val, by unfold ProtoConfig.M; omega⟩
  ver _ := 0
  valVer _ := none

/-- Concrete atomic transitions (NO global clean-target or no-pin oracle guards). -/
inductive RetStep (cfg : ProtoConfig) : RetState cfg → RetState cfg → Prop where
  /-- 1. Validate root `q` and publish `pin (root q).1` (only from idle `none`). -/
  | validatePin (s : RetState cfg) (t : Fin cfg.P) (q : Fin cfg.R)
      (hIdle : s.A t = .none)
      (hNoScan : s.scan t = none) :
      RetStep cfg s
        { s with
          A := fupd s.A t (.pin (s.root q).1)
          valVer := fupd s.valVer t (some (q, s.ver q)) }

  /-- 2. Transition validated `pin x` to `keep (x, b)` when `root q = (x, b)` was validated. -/
  | switchToKeep (s : RetState cfg) (t : Fin cfg.P) (q : Fin cfg.R) (x : Fin cfg.M)
      (b : Fin cfg.T) (v : Nat)
      (hPin : s.A t = .pin x)
      (hNoScan : s.scan t = none)
      (hVal : s.valVer t = some (q, v))
      (hRoot : s.root q = (x, b))
      (hFresh : s.ver q = v) :
      RetStep cfg s
        { s with
          A := fupd s.A t (.keep (x, b)) }

  /-- 3. Claim a free directory entry `D[i] = free j` and begin scanning at `cursor = 0`. -/
  | claimFree (s : RetState cfg) (t : Fin cfg.P) (i : Fin cfg.S) (j : Fin cfg.M)
      (hKeep : ∃ h, s.A t = .keep h)
      (hNoScan : s.scan t = none)
      (hFree : s.D i = .free j) :
      RetStep cfg s
        { s with
          D := fupd s.D i .busy
          scan := fupd s.scan t (some {
            dirIdx := i
            target := j
            cursor := 0
            hcursor := Nat.zero_le _
            excl := fun _ => false
            written := false
          }) }

  /-- 4. Scan ONE peer lease `u = cursor` (single atomic read of `A[u]`). -/
  | scanPeer (s : RetState cfg) (t : Fin cfg.P) (sc : ScanState cfg)
      (hScan : s.scan t = some sc)
      (hLt : sc.cursor < cfg.P)
      (hNotPin : s.A ⟨sc.cursor, hLt⟩ ≠ .pin sc.target) :
      RetStep cfg s
        { s with
          scan := fupd s.scan t (some {
            dirIdx := sc.dirIdx
            target := sc.target
            cursor := sc.cursor + 1
            hcursor := hLt
            excl :=
              match s.A ⟨sc.cursor, hLt⟩ with
              | .keep (x, c) =>
                  if x = sc.target then fun tag => sc.excl tag || decide (tag = c)
                  else sc.excl
              | _ => sc.excl
            written := false
          }) }

  /-- 5. Write payload into `sc.target` once the concrete scan reached `cursor = P`.
         Notice: NO global `∀ u, A u ≠ pin target` guard! -/
  | writePayload (s : RetState cfg) (t : Fin cfg.P) (sc : ScanState cfg)
      (hScan : s.scan t = some sc)
      (hDone : sc.cursor = cfg.P) :
      RetStep cfg s
        { s with
          scan := fupd s.scan t (some { sc with written := true }) }

  /-- 6. Execute direct root CAS from `h` to `(sc.target, b')` once scan finished and
         `b'` was not excluded during the scan. Notice: NO global `isCleanFor` guard! -/
  | commitCAS (s : RetState cfg) (t : Fin cfg.P) (q : Fin cfg.R)
      (sc : ScanState cfg) (h : Fin cfg.M × Fin cfg.T) (b' : Fin cfg.T)
      (hKeep : s.A t = .keep h)
      (hScan : s.scan t = some sc)
      (hDone : sc.cursor = cfg.P)
      (hWritten : sc.written = true)
      (hTagFree : sc.excl b' = false)
      (hRootEq : s.root q = h) :
      RetStep cfg s
        { s with
          root := fupd s.root q (sc.target, b')
          D := fupd s.D sc.dirIdx (.free h.1)
          owed := fupd s.owed sc.dirIdx h.1
          A := fupd s.A t .none
          scan := fupd s.scan t none
          ver := fupd s.ver q (s.ver q + 1)
          valVer := fupd s.valVer t none }

  /-- 7. Abort/release a claimed directory entry back to `free sc.target`. -/
  | abortClaim (s : RetState cfg) (t : Fin cfg.P) (sc : ScanState cfg)
      (hScan : s.scan t = some sc) :
      RetStep cfg s
        { s with
          D := fupd s.D sc.dirIdx (.free sc.target)
          scan := fupd s.scan t none }

  /-- 8. Clear an announcement when not holding a claimed directory entry. -/
  | clearAnn (s : RetState cfg) (t : Fin cfg.P)
      (hNoScan : s.scan t = none) :
      RetStep cfg s
        { s with
          A := fupd s.A t .none
          valVer := fupd s.valVer t none }

/-- Reachability in the concrete retention-only transition system. -/
inductive RetReachable (cfg : ProtoConfig) : RetState cfg → Prop where
  | init : RetReachable cfg (retInit cfg)
  | step {s s'} : RetReachable cfg s → RetStep cfg s s' → RetReachable cfg s'

/-- Inductive invariant of the concrete retention-only protocol. -/
structure ConcreteInv (cfg : ProtoConfig) (s : RetState cfg) : Prop where
  /-- Roots are pairwise distinct slots. -/
  rootsInj : ∀ q1 q2, (s.root q1).1 = (s.root q2).1 → q1 = q2
  /-- Directory owed slots are pairwise distinct. -/
  owedInj : ∀ i1 i2, s.owed i1 = s.owed i2 → i1 = i2
  /-- Every directory owed slot is disjoint from every live root slot. -/
  rootOwedDisj : ∀ q i, (s.root q).1 ≠ s.owed i
  /-- A free directory entry holds its owed slot. -/
  freeEqOwed : ∀ i j, s.D i = .free j → s.owed i = j
  /-- Every active scan owns a busy entry matching its owed slot, uniquely across leases. -/
  scanOwns : ∀ t sc, s.scan t = some sc →
    s.D sc.dirIdx = .busy ∧ s.owed sc.dirIdx = sc.target
  scanUnique : ∀ t1 t2 sc1 sc2,
    s.scan t1 = some sc1 → s.scan t2 = some sc2 →
    sc1.dirIdx = sc2.dirIdx → t1 = t2
  /-- Key concrete scan invariant 1: no already-scanned peer `u < sc.cursor` pins `sc.target`. -/
  scannedNoPin : ∀ t sc, s.scan t = some sc →
    ∀ u : Fin cfg.P, u.val < sc.cursor → s.A u ≠ .pin sc.target
  /-- Key concrete scan invariant 2: no already-scanned peer `u < sc.cursor` holds
      `keep (sc.target, c)` for any unexcluded tag `c`. -/
  scannedNoKeep : ∀ t sc, s.scan t = some sc →
    ∀ u : Fin cfg.P, u.val < sc.cursor →
    ∀ c : Fin cfg.T, sc.excl c = false → s.A u ≠ .keep (sc.target, c)

/-- Helper: any actively scanned target is strictly nonroot. -/
theorem ConcreteInv.scan_target_nonroot {cfg : ProtoConfig} {s : RetState cfg}
    (hInv : ConcreteInv cfg s) {t : Fin cfg.P} {sc : ScanState cfg}
    (hSc : s.scan t = some sc) (q : Fin cfg.R) :
    (s.root q).1 ≠ sc.target := by
  have hOw := (hInv.scanOwns t sc hSc).2
  rw [← hOw]
  exact hInv.rootOwedDisj q sc.dirIdx

theorem concreteInv_init (cfg : ProtoConfig) : ConcreteInv cfg (retInit cfg) where
  rootsInj q1 q2 h := by
    simp only [retInit] at h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  owedInj i1 i2 h := by
    simp only [retInit] at h
    have hv := congrArg Fin.val h
    simp at hv
    exact Fin.ext hv
  rootOwedDisj q i h := by
    simp only [retInit] at h
    have hv := congrArg Fin.val h
    simp at hv
    have := q.isLt
    omega
  freeEqOwed i j h := by
    simp only [retInit, RetDir.free.injEq] at h
    exact h
  scanOwns _ _ h := by simp [retInit] at h
  scanUnique _ _ _ _ h := by simp [retInit] at h
  scannedNoPin _ _ h := by simp [retInit] at h
  scannedNoKeep _ _ h := by simp [retInit] at h

theorem concreteInv_step {cfg : ProtoConfig} {s s' : RetState cfg}
    (hInv : ConcreteInv cfg s) (hStep : RetStep cfg s s') : ConcreteInv cfg s' := by
  cases hStep with
  | validatePin t q hIdle hNoScan =>
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := hInv.freeEqOwed
      scanOwns := hInv.scanOwns
      scanUnique := hInv.scanUnique
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro t' sc hSc u hu hEq
      by_cases hut : u = t
      · subst hut
        simp [fupd] at hEq
        exact hInv.scan_target_nonroot hSc q hEq
      · simp [fupd, hut] at hEq
        exact hInv.scannedNoPin t' sc hSc u hu hEq
    · intro t' sc hSc u hu c hExcl hEq
      by_cases hut : u = t
      · subst hut; simp [fupd] at hEq
      · simp [fupd, hut] at hEq
        exact hInv.scannedNoKeep t' sc hSc u hu c hExcl hEq

  | switchToKeep t q x b v hPin hNoScan hVal hRoot hFresh =>
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := hInv.freeEqOwed
      scanOwns := hInv.scanOwns
      scanUnique := hInv.scanUnique
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro t' sc hSc u hu hEq
      by_cases hut : u = t
      · subst hut; simp [fupd] at hEq
      · simp [fupd, hut] at hEq
        exact hInv.scannedNoPin t' sc hSc u hu hEq
    · intro t' sc hSc u hu c hExcl hEq
      by_cases hut : u = t
      · subst hut
        simp [fupd] at hEq
        have hx : x = sc.target := hEq.1
        have hnr := hInv.scan_target_nonroot hSc q
        rw [hRoot] at hnr
        exact hnr hx
      · simp [fupd, hut] at hEq
        exact hInv.scannedNoKeep t' sc hSc u hu c hExcl hEq

  | claimFree t i j hKeep hNoScan hFree =>
    have hOwedJ : s.owed i = j := hInv.freeEqOwed i j hFree
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := ?_
      scanOwns := ?_
      scanUnique := ?_
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro i' j' hF'
      by_cases hi : i' = i
      · subst hi; simp [fupd] at hF'
      · simp [fupd, hi] at hF'
        exact hInv.freeEqOwed i' j' hF'
    · intro t' sc hSc
      by_cases ht : t' = t
      · rcases ht.symm with rfl
        simp [fupd] at hSc
        subst hSc
        exact ⟨by simp [fupd], hOwedJ⟩
      · simp [fupd, ht] at hSc
        have ⟨hB, hO⟩ := hInv.scanOwns t' sc hSc
        have hNe : sc.dirIdx ≠ i := by
          intro hEq; rw [hEq, hFree] at hB; cases hB
        exact ⟨by simp [fupd, hNe, hB], hO⟩
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl
        simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2
        have hB2 := (hInv.scanOwns t2 sc2 h2).1
        rw [← hDir, hFree] at hB2; cases hB2
      · rcases h2t.symm with rfl
        simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1
        have hB1 := (hInv.scanOwns t1 sc1 h1).1
        rw [hDir, hFree] at hB1; cases hB1
      · simp [fupd, h1t] at h1
        simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc hSc u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc; dsimp at hu; omega
      · simp [fupd, ht] at hSc
        exact hInv.scannedNoPin t' sc hSc u hu
    · intro t' sc hSc u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc; subst hSc; dsimp at hu; omega
      · simp [fupd, ht] at hSc
        exact hInv.scannedNoKeep t' sc hSc u hu c hExcl

  | scanPeer t sc hScan hLt hNotPin =>
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := hInv.freeEqOwed
      scanOwns := ?_
      scanUnique := ?_
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro t' sc' hSc'
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scanOwns t sc hScan
      · simp [fupd, ht] at hSc'
        exact hInv.scanOwns t' sc' hSc'
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl; simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2
        exact hInv.scanUnique t t2 sc sc2 hScan h2 hDir
      · rcases h2t.symm with rfl; simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1
        exact hInv.scanUnique t1 t sc1 sc h1 hScan hDir
      · simp [fupd, h1t] at h1
        simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        by_cases hEqCur : u.val = sc.cursor
        · have huEq : u = ⟨sc.cursor, hLt⟩ := Fin.ext hEqCur
          rw [huEq]; exact hNotPin
        · have huLt : u.val < sc.cursor := by dsimp at hu; omega
          exact hInv.scannedNoPin t sc hScan u huLt
      · simp [fupd, ht] at hSc'
        exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        by_cases hEqCur : u.val = sc.cursor
        · have huEq : u = ⟨sc.cursor, hLt⟩ := Fin.ext hEqCur
          rw [huEq]
          intro hKeepEq
          dsimp at hExcl
          rw [hKeepEq] at hExcl
          simp at hExcl
        · have huLt : u.val < sc.cursor := by dsimp at hu; omega
          have hExclOld : sc.excl c = false := by
            dsimp at hExcl
            cases hAu : s.A ⟨sc.cursor, hLt⟩ with
            | none => rw [hAu] at hExcl; exact hExcl
            | pin _ => rw [hAu] at hExcl; exact hExcl
            | keep p =>
              rw [hAu] at hExcl
              by_cases hp : p.1 = sc.target
              · simp [hp] at hExcl; exact hExcl.1
              · simp [hp] at hExcl; exact hExcl
          exact hInv.scannedNoKeep t sc hScan u huLt c hExclOld
      · simp [fupd, ht] at hSc'
        exact hInv.scannedNoKeep t' sc' hSc' u hu c hExcl

  | writePayload t sc hScan hDone =>
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := hInv.freeEqOwed
      scanOwns := ?_
      scanUnique := ?_
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro t' sc' hSc'
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scanOwns t sc hScan
      · simp [fupd, ht] at hSc'
        exact hInv.scanOwns t' sc' hSc'
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      by_cases h1t : t1 = t <;> by_cases h2t : t2 = t
      · rw [h1t, h2t]
      · rcases h1t.symm with rfl; simp [fupd] at h1; subst h1
        simp [fupd, h2t] at h2
        exact hInv.scanUnique t t2 sc sc2 hScan h2 hDir
      · rcases h2t.symm with rfl; simp [fupd] at h2; subst h2
        simp [fupd, h1t] at h1
        exact hInv.scanUnique t1 t sc1 sc h1 hScan hDir
      · simp [fupd, h1t] at h1
        simp [fupd, h2t] at h2
        exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scannedNoPin t sc hScan u hu
      · simp [fupd, ht] at hSc'
        exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'; subst hSc'
        exact hInv.scannedNoKeep t sc hScan u hu c hExcl
      · simp [fupd, ht] at hSc'
        exact hInv.scannedNoKeep t' sc' hSc' u hu c hExcl

  | commitCAS t q sc h b' hKeep hScan hDone hWritten hTagFree hRootEq =>
    have hOwSc : s.owed sc.dirIdx = sc.target := (hInv.scanOwns t sc hScan).2
    refine {
      rootsInj := ?_
      owedInj := ?_
      rootOwedDisj := ?_
      freeEqOwed := ?_
      scanOwns := ?_
      scanUnique := ?_
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro q1 q2 hEq
      by_cases h1q : q1 = q <;> by_cases h2q : q2 = q
      · rw [h1q, h2q]
      · subst h1q; simp [fupd, h2q] at hEq
        exfalso; exact hInv.scan_target_nonroot hScan q2 hEq.symm
      · subst h2q; simp [fupd, h1q] at hEq
        exfalso; exact hInv.scan_target_nonroot hScan q1 hEq
      · simp [fupd, h1q, h2q] at hEq
        exact hInv.rootsInj q1 q2 hEq
    · intro i1 i2 hEq
      by_cases h1i : i1 = sc.dirIdx <;> by_cases h2i : i2 = sc.dirIdx
      · rw [h1i, h2i]
      · subst h1i; simp [fupd, h2i] at hEq
        exfalso
        have hr := hInv.rootOwedDisj q i2
        rw [hRootEq] at hr; exact hr hEq
      · subst h2i; simp [fupd, h1i] at hEq
        exfalso
        have hr := hInv.rootOwedDisj q i1
        rw [hRootEq] at hr; exact hr hEq.symm
      · simp [fupd, h1i, h2i] at hEq
        exact hInv.owedInj i1 i2 hEq
    · intro q' i' hEq
      by_cases hq : q' = q <;> by_cases hi : i' = sc.dirIdx
      · rcases hq.symm with rfl; subst hi; simp [fupd] at hEq
        have hr := hInv.rootOwedDisj q sc.dirIdx
        rw [hRootEq, hOwSc] at hr; exact hr hEq.symm
      · rcases hq.symm with rfl; simp [fupd, hi] at hEq
        rw [← hOwSc] at hEq
        exact hi (hInv.owedInj sc.dirIdx i' hEq).symm
      · subst hi; simp [fupd, hq] at hEq
        have hr : (s.root q').1 = (s.root q).1 := by rw [hRootEq]; exact hEq
        exact hq (hInv.rootsInj q' q hr)
      · simp [fupd, hq, hi] at hEq
        exact hInv.rootOwedDisj q' i' hEq
    · intro i' j' hF'
      by_cases hi : i' = sc.dirIdx
      · subst hi; simp [fupd] at hF' ⊢; exact hF'
      · simp [fupd, hi] at hF' ⊢
        exact hInv.freeEqOwed i' j' hF'
    · intro t' sc' hSc'
      by_cases ht : t' = t
      · rcases ht.symm with rfl; simp [fupd] at hSc'
      · simp [fupd, ht] at hSc'
        have ⟨hB, hO⟩ := hInv.scanOwns t' sc' hSc'
        have hNe : sc'.dirIdx ≠ sc.dirIdx := by
          intro hEq; exact ht (hInv.scanUnique t' t sc' sc hSc' hScan hEq)
        exact ⟨by simp [fupd, hNe, hB], by simp [fupd, hNe, hO]⟩
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      have h1t : t1 ≠ t := by intro he; subst he; simp [fupd] at h1
      have h2t : t2 ≠ t := by intro he; subst he; simp [fupd] at h2
      simp [fupd, h1t] at h1
      simp [fupd, h2t] at h2
      exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      have ht : t' ≠ t := by intro he; subst he; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      by_cases hut : u = t
      · subst hut; simp [fupd]
      · simp [fupd, hut]
        exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      have ht : t' ≠ t := by intro he; subst he; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      by_cases hut : u = t
      · subst hut; simp [fupd]
      · simp [fupd, hut]
        exact hInv.scannedNoKeep t' sc' hSc' u hu c hExcl

  | abortClaim t sc hScan =>
    have hOwSc : s.owed sc.dirIdx = sc.target := (hInv.scanOwns t sc hScan).2
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := ?_
      scanOwns := ?_
      scanUnique := ?_
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro i' j' hF'
      by_cases hi : i' = sc.dirIdx
      · subst hi; simp [fupd] at hF'; rw [← hF']; exact hOwSc
      · simp [fupd, hi] at hF'
        exact hInv.freeEqOwed i' j' hF'
    · intro t' sc' hSc'
      have ht : t' ≠ t := by intro he; subst he; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      have ⟨hB, hO⟩ := hInv.scanOwns t' sc' hSc'
      have hNe : sc'.dirIdx ≠ sc.dirIdx := by
        intro hEq; exact ht (hInv.scanUnique t' t sc' sc hSc' hScan hEq)
      exact ⟨by simp [fupd, hNe, hB], hO⟩
    · intro t1 t2 sc1 sc2 h1 h2 hDir
      have h1t : t1 ≠ t := by intro he; subst he; simp [fupd] at h1
      have h2t : t2 ≠ t := by intro he; subst he; simp [fupd] at h2
      simp [fupd, h1t] at h1
      simp [fupd, h2t] at h2
      exact hInv.scanUnique t1 t2 sc1 sc2 h1 h2 hDir
    · intro t' sc' hSc' u hu
      have ht : t' ≠ t := by intro he; subst he; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      have ht : t' ≠ t := by intro he; subst he; simp [fupd] at hSc'
      simp [fupd, ht] at hSc'
      exact hInv.scannedNoKeep t' sc' hSc' u hu c hExcl

  | clearAnn t hNoScan =>
    refine {
      rootsInj := hInv.rootsInj
      owedInj := hInv.owedInj
      rootOwedDisj := hInv.rootOwedDisj
      freeEqOwed := hInv.freeEqOwed
      scanOwns := hInv.scanOwns
      scanUnique := hInv.scanUnique
      scannedNoPin := ?_
      scannedNoKeep := ?_
    }
    · intro t' sc' hSc' u hu
      by_cases hut : u = t
      · subst hut; simp [fupd]
      · simp [fupd, hut]
        exact hInv.scannedNoPin t' sc' hSc' u hu
    · intro t' sc' hSc' u hu c hExcl
      by_cases hut : u = t
      · subst hut; simp [fupd]
      · simp [fupd, hut]
        exact hInv.scannedNoKeep t' sc' hSc' u hu c hExcl

theorem retReachable_concreteInv {cfg : ProtoConfig} {s : RetState cfg}
    (hr : RetReachable cfg s) : ConcreteInv cfg s := by
  induction hr with
  | init => exact concreteInv_init cfg
  | step _ hStep ih => exact concreteInv_step ih hStep

/--
  **Theorem (Concrete Retention Payload Exclusion — Discharged Without Guard)**:
  Whenever a writer completes its one-by-one peer scan (`sc.cursor = cfg.P`),
  no lease in the system pins `sc.target`. Thus `writePayload` never overwrites
  a validated reader copy — proved from concrete scanning, not an oracle guard.
-/
theorem concrete_retention_payload_exclusion {cfg : ProtoConfig} {s : RetState cfg}
    (hr : RetReachable cfg s) {t : Fin cfg.P} {sc : ScanState cfg}
    (hSc : s.scan t = some sc) (hDone : sc.cursor = cfg.P) :
    ∀ u : Fin cfg.P, s.A u ≠ .pin sc.target := by
  intro u
  have hInv := retReachable_concreteInv hr
  exact hInv.scannedNoPin t sc hSc u (by rw [hDone]; exact u.isLt)

/--
  **Theorem (Concrete Retention Clean-Target Guard Discharged)**:
  Whenever a writer completes its one-by-one peer scan (`sc.cursor = cfg.P`) and
  chooses an unexcluded tag `b'` (`sc.excl b' = false`), no lease in the system
  holds `keep (sc.target, b')` — discharging the abstract `isCleanFor` guard
  directly from concrete scanning.
-/
theorem concrete_retention_clean_target {cfg : ProtoConfig} {s : RetState cfg}
    (hr : RetReachable cfg s) {t : Fin cfg.P} {sc : ScanState cfg}
    (hSc : s.scan t = some sc) (hDone : sc.cursor = cfg.P)
    {b' : Fin cfg.T} (hTagFree : sc.excl b' = false) :
    ∀ u : Fin cfg.P, s.A u ≠ .keep (sc.target, b') := by
  intro u
  have hInv := retReachable_concreteInv hr
  exact hInv.scannedNoKeep t sc hSc u (by rw [hDone]; exact u.isLt) b' hTagFree

end B2
