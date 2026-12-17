import B2.LowerBound

/-!
Single-active-root projection. State ranges over cuts, with a ghost publication
count. A solo path supplies one target and a matching pause cut when required.
Neither solo target admissibility nor the pause premise mentions forbidden
identities. Readers and solo paths still have to be supplied by a refinement.
-/
namespace B2

structure SoloCuts (M T f B d : Nat) where
  hT : 1 ≤ T
  hB : f + 1 ≤ B
  hd : d ≤ B
  State : Type
  word : State → Pair M T
  epoch : State → Nat
  validated : State → Fin B → Nat
  paused : State → Fin B → Bool
  pinned : State → Fin B → Option (Fin M)
  parked : State → Fin B → Option (Pair M T × Fin M)
  init : State
  init_no_paused : ∀ c, paused init c = false
  init_no_pinned : ∀ c, pinned init c = none
  init_no_parked : ∀ c, parked init c = none
  pinned_implies_paused : ∀ s c x, pinned s c = some x → paused s c = true
  parked_implies_paused : ∀ s c p, parked s c = some p → paused s c = true
  parked_is_designated : ∀ s c p, parked s c = some p → c.val < d
  pinned_parked_disjoint : ∀ s c, ¬ (pinned s c ≠ none ∧ parked s c ≠ none)
  past : ∀ s c p, parked s c = some p → validated s c ≤ epoch s
  -- Immediate resumption is possible. A successful CAS must be fresh.
  resumeSuccess : State → Fin B → Prop
  strongCAS : ∀ s c p, parked s c = some p → word s = p.1 → resumeSuccess s c
  freshness : ∀ s c, resumeSuccess s c → validated s c = epoch s
  pin : ∀ s c, paused s c = false → countFin (paused s) < f →
    ∃ s', word s' = word s ∧
      (∀ u, paused s' u = if u == c then true else paused s u) ∧
      (∀ u, pinned s' u = if u == c then some (word s).1 else pinned s u) ∧
      parked s' = parked s
  release : ∀ s c x, pinned s c = some x →
    ∃ s', word s' = word s ∧
      (∀ u, paused s' u = if u == c then false else paused s u) ∧
      (∀ u, pinned s' u = if u == c then none else pinned s u) ∧
      parked s' = parked s
  solo : ∀ s c, paused s c = false → countFin (paused s) ≤ f →
    ∃ s', (word s').1 ≠ (word s).1 ∧
      slotPinned (pinned s) (word s').1 = false ∧
      slotReserved (parked s) (word s').1 = false ∧
      epoch s < epoch s' ∧
      (∀ u p, parked s u = some p → validated s' u = validated s u) ∧
      paused s' = paused s ∧ pinned s' = pinned s ∧ parked s' = parked s ∧
      (c.val < d → countFin (paused s) < f →
        ∃ z, word z = word s ∧
          (∀ u, paused z u = if u == c then true else paused s u) ∧
          pinned z = pinned s ∧
          (∀ u, parked z u = if u == c then some (word s, (word s').1) else parked s u))

variable {M T f B d : Nat}

private theorem by_not_true {x : Bool} (h : x = true → False) : x = false := by
  cases x with
  | false => rfl
  | true => exact False.elim (h rfl)

theorem SoloCuts.no_restore (C : SoloCuts M T f B d) {s z : C.State}
    (later : C.epoch s < C.epoch z)
    (same : ∀ u p, C.parked s u = some p → C.validated z u = C.validated s u)
    (fixed : C.parked z = C.parked s) :
    identityForbidden (C.parked s) (C.word s) (C.word z) = false := by
  unfold identityForbidden
  apply by_not_true
  intro bad
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp bad
  cases h : C.parked s u with
  | none => simp [h] at hu
  | some p =>
    have heq : p.1 = C.word z := by
      cases p with
      | mk e j =>
        simp only [h, Bool.and_eq_true, beq_iff_eq] at hu
        exact hu.1
    have hz : C.parked z u = some p := by rw [fixed, h]
    have fresh := C.freshness z u (C.strongCAS z u p hz heq.symm)
    rw [same u p h] at fresh
    exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt (C.past s u p h) later)) fresh

private theorem avoids_root {w z : Pair M T} (h : z.1 ≠ w.1) :
    slotIsRoot (fun _ : Fin 1 => w) z.1 = false := by
  unfold slotIsRoot
  apply by_not_true
  intro bad
  obtain ⟨_, _, he⟩ := List.any_eq_true.mp bad
  exact h (beq_iff_eq.mp he).symm

def SoloCuts.interface (C : SoloCuts M T f B d) : AdversaryInterface 1 M T f B d where
  hR := Nat.le_refl _
  hT := C.hT
  hB := C.hB
  hd := C.hd
  State := C.State
  root := fun s _ => C.word s
  paused := C.paused
  pinned := C.pinned
  parked := C.parked
  init := C.init
  init_no_paused := C.init_no_paused
  init_no_pinned := C.init_no_pinned
  init_no_parked := C.init_no_parked
  roots_distinct := fun _ _ _ _ => by omega
  pinned_implies_paused := C.pinned_implies_paused
  parked_implies_paused := C.parked_implies_paused
  parked_is_designated := C.parked_is_designated
  pinned_parked_disjoint := C.pinned_parked_disjoint
  pinReader := by
    intro s _ c hi hf
    obtain ⟨z, hw, rest⟩ := C.pin s c hi hf
    exact ⟨z, funext (fun _ => hw), rest⟩
  releaseReader := by
    intro s c x h
    obtain ⟨z, hw, rest⟩ := C.release s c x h
    exact ⟨z, funext (fun _ => hw), rest⟩
  soloMove := by
    intro s q c hi hf
    obtain ⟨z, hn, hp, hr, hl, hs, ha, hb, hc, _⟩ := C.solo s c hi hf
    exact ⟨z, fun q' h => False.elim (h (by omega)),
      hn, avoids_root (w := C.word s) (z := C.word z) hn, hp, hr, C.no_restore hl hs hc, ha, hb, hc⟩
  designatedProbe := by
    intro s q c hd hi hf
    obtain ⟨z, hn, hp, hr, hl, hs, ha, hb, hc, cut⟩ := C.solo s c hi (Nat.le_of_lt hf)
    obtain ⟨y, hw, rest⟩ := cut hd hf
    exact ⟨(C.word z).1, (C.word z).2, hn, avoids_root (w := C.word s) (z := C.word z) hn, hp, hr,
      C.no_restore hl hs hc,
      ⟨z, fun q' h => False.elim (h (by omega)), rfl, ha, hb, hc⟩,
      ⟨y, funext (fun _ => hw), rest⟩⟩

theorem cuts_lower_bound {R : Nat} (hR : 1 ≤ R) (hslots : R ≤ M)
    (C : SoloCuts (M - (R - 1)) T f B d) : capacity R f T d ≤ M :=
  restricted_root_lower_bound hR hslots C.interface

end B2
