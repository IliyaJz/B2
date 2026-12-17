/-
  B2 · Stage 2B · Layer 2: Adaptive Lower Bounds & Reader Padding (Sections 2 and 3)
  Formalizes with zero `sorry` and zero custom axioms:
    1. Basic reader-pinning lower bound: M >= R + f + 1.
    2. §3.2 Adaptive fixed-set adversary for target retention (d >= f): M >= R + f + 1 + f / T.
    3. §3.3 Mixed-case corollary via padding by pinned readers (d < f): M >= R + f + 1 + d / T.
    4. Unified Theorem: for all M < capacity R f T d, no valid implementation exists.
-/
import B2.Arithmetic

namespace B2

/-- Root comparison identity (slot, tag). -/
abbrev Pair (M T : Nat) := Fin M × Fin T

def isParkedOn {M T B : Nat} (parked : Fin B → Option (Pair M T × Fin M))
    (c : Fin B) : Bool :=
  (parked c).isSome

/-- A slot is pinned by some paused reader. -/
def slotPinned {M B : Nat} (pinned : Fin B → Option (Fin M)) (x : Fin M) : Bool :=
  (List.finRange B).any (fun c => pinned c == some x)

/-- A slot is exclusively reserved as a target by some parked designated writer. -/
def slotReserved {M T B : Nat} (parked : Fin B → Option (Pair M T × Fin M)) (x : Fin M) : Bool :=
  (List.finRange B).any (fun c =>
    match parked c with
    | some (_, j) => j == x
    | none => false)

/-- A slot is currently live on some root. -/
def slotIsRoot {R M T : Nat} (root : Fin R → Pair M T) (x : Fin M) : Bool :=
  (List.finRange R).any (fun q => (root q).1 == x)

/-- A slot is currently live on some root other than `q0`. -/
def slotIsOtherRoot {R M T : Nat} (root : Fin R → Pair M T) (q0 : Fin R) (x : Fin M) : Bool :=
  (List.finRange R).any (fun q => q != q0 && (root q).1 == x)

/-- A comparison identity `h` is forbidden on `q0` if some parked designated writer
    expects `h` and `h` has already been displaced from `q0` (freshness safety, §3). -/
def identityForbidden {M T B : Nat}
    (parked : Fin B → Option (Pair M T × Fin M)) (cur : Pair M T) (h : Pair M T) : Bool :=
  (List.finRange B).any (fun c =>
    match parked c with
    | some (exp, _) => exp == h && exp != cur
    | none => false)

/--
  Explicit Representation & Solo-Extension Interface (Section 2).
  Every modeling assumption required by the lower bound is an explicit field here;
  zero hidden axioms are used.
-/
structure AdversaryInterface (R M T f B d : Nat) where
  hR : 1 ≤ R
  hT : 1 ≤ T
  hB : f + 1 ≤ B
  hd : d ≤ B
  State : Type
  root : State → Fin R → Pair M T
  paused : State → Fin B → Bool
  pinned : State → Fin B → Option (Fin M)
  parked : State → Fin B → Option (Pair M T × Fin M)
  init : State
  init_no_paused : ∀ c, paused init c = false
  init_no_pinned : ∀ c, pinned init c = none
  init_no_parked : ∀ c, parked init c = none
  roots_distinct : ∀ s (q1 q2 : Fin R), (root s q1).1 = (root s q2).1 → q1 = q2
  pinned_implies_paused : ∀ s c x, pinned s c = some x → paused s c = true
  parked_implies_paused : ∀ s c p, parked s c = some p → paused s c = true
  parked_is_designated : ∀ s c p, parked s c = some p → c.val < d
  pinned_parked_disjoint : ∀ s c, ¬ (pinned s c ≠ none ∧ parked s c ≠ none)
  pinReader : ∀ (s : State) (q : Fin R) (c : Fin B),
    paused s c = false →
    countFin (paused s) < f →
    ∃ s' : State,
      root s' = root s ∧
      (∀ c', paused s' c' = if c' == c then true else paused s c') ∧
      (∀ c', pinned s' c' = if c' == c then some (root s q).1 else pinned s c') ∧
      parked s' = parked s
  releaseReader : ∀ (s : State) (c : Fin B) (x : Fin M),
    pinned s c = some x →
    ∃ s' : State,
      root s' = root s ∧
      (∀ c', paused s' c' = if c' == c then false else paused s c') ∧
      (∀ c', pinned s' c' = if c' == c then none else pinned s c') ∧
      parked s' = parked s
  soloMove : ∀ (s : State) (q : Fin R) (c : Fin B),
    paused s c = false →
    countFin (paused s) ≤ f →
    ∃ s' : State,
      (∀ q', q' ≠ q → root s' q' = root s q') ∧
      (root s' q).1 ≠ (root s q).1 ∧
      slotIsRoot (root s) (root s' q).1 = false ∧
      slotPinned (pinned s) (root s' q).1 = false ∧
      slotReserved (parked s) (root s' q).1 = false ∧
      identityForbidden (parked s) (root s q) (root s' q) = false ∧
      paused s' = paused s ∧
      pinned s' = pinned s ∧
      parked s' = parked s
  designatedProbe : ∀ (s : State) (q : Fin R) (c : Fin B),
    c.val < d →
    paused s c = false →
    countFin (paused s) < f →
    ∃ (j : Fin M) (b : Fin T),
      j ≠ (root s q).1 ∧
      slotIsRoot (root s) j = false ∧
      slotPinned (pinned s) j = false ∧
      slotReserved (parked s) j = false ∧
      identityForbidden (parked s) (root s q) (j, b) = false ∧
      (∃ s_commit : State,
        (∀ q', q' ≠ q → root s_commit q' = root s q') ∧
        root s_commit q = (j, b) ∧
        paused s_commit = paused s ∧
        pinned s_commit = pinned s ∧
        parked s_commit = parked s) ∧
      (∃ s_park : State,
        root s_park = root s ∧
        (∀ c', paused s_park c' = if c' == c then true else paused s c') ∧
        pinned s_park = pinned s ∧
        (∀ c', parked s_park c' = if c' == c then some (root s q, j) else parked s c'))

/-! ### Counting Utilities -/

theorem countFin_update_true {n : Nat} (P : Fin n → Bool) (c : Fin n) (h : P c = false) :
    countFin (fun x => if x == c then true else P x) = countFin P + 1 := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)), c ∈ l → l.Nodup →
      l.countP (fun x => if x == c then true else P x) = l.countP P + 1 := by
    intro l hmem hnd
    induction l with
    | nil => simp at hmem
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        have htail : t.countP (fun x => if x == c then true else P x) = t.countP P := by
          apply List.countP_congr
          intro y hy
          have hne : (y == c) = false := by
            cases hyb : (y == c)
            · rfl
            · exfalso; exact hnd'.1 (beq_iff_eq.mp hyb ▸ hy)
          simp [hne]
        simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte, h, htail, Bool.false_eq_true, Nat.add_zero]
      | inr hmt =>
        have hne : (a == c) = false := by
          cases hab : (a == c)
          · rfl
          · exfalso; exact hnd'.1 (beq_iff_eq.mp hab ▸ hmt)
        have ih' := ih hmt hnd'.2
        simp only [List.countP_cons, hne, Bool.false_eq_true, ↓reduceIte, ih']
        cases P a <;> simp <;> omega
  exact hgen (List.finRange n) (mem_finRange_self c) (nodup_finRange_self n)

theorem countFin_update_false {n : Nat} (P : Fin n → Bool) (c : Fin n) (h : P c = true) :
    countFin (fun x => if x == c then false else P x) + 1 = countFin P := by
  have hinv := countFin_update_true (fun x => if x == c then false else P x) c (by simp)
  have heq : (fun x => if x == c then true else if x == c then false else P x) = P := by
    funext x
    by_cases hxc : x = c
    · subst hxc; simp [h]
    · have hbf : (x == c) = false := beq_false_of_ne hxc
      simp [hbf]
  rw [heq] at hinv
  omega

theorem countFin_image_inj {k n : Nat} (g : Fin k → Fin n)
    (hinj : ∀ a b, g a = g b → a = b) :
    countFin (fun y => (List.finRange k).any (fun a => g a == y)) = k := by
  have hgen : ∀ (l : List (Fin k)), l.Nodup →
      countFin (fun y => l.any (fun a => g a == y)) = l.length := by
    intro l hnd
    induction l with
    | nil => unfold countFin; simp
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      have ih' := ih hnd'.2
      have hnot : (t.any (fun x => g x == g a)) = false := by
        cases hta : t.any (fun x => g x == g a)
        · rfl
        · exfalso
          rcases List.any_eq_true.mp hta with ⟨x, hxt, hxg⟩
          have hxa : x = a := hinj x a (beq_iff_eq.mp hxg)
          exact hnd'.1 (hxa ▸ hxt)
      have hupd := countFin_update_true (fun y => t.any (fun x => g x == y)) (g a) hnot
      have heq : (fun y => (a :: t).any (fun x => g x == y)) =
          (fun y => if y == g a then true else t.any (fun x => g x == y)) := by
        funext y
        simp only [List.any_cons]
        by_cases hy : y = g a
        · subst hy; simp
        · have h1 : (g a == y) = false := beq_false_of_ne (Ne.symm hy)
          have h2 : (y == g a) = false := beq_false_of_ne hy
          simp [h1, h2]
      rw [heq, hupd, ih']
      simp
  have := hgen (List.finRange k) (nodup_finRange_self k)
  rw [List.length_finRange k] at this
  exact this

theorem countFin_disjoint_union {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ x, ¬ (P x = true ∧ Q x = true)) :
    countFin (fun x => P x || Q x) = countFin P + countFin Q := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)),
      l.countP (fun x => P x || Q x) = l.countP P + l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a <;> cases hQa : Q a
      · simp [List.countP_cons, hPa, hQa]; omega
      · simp [List.countP_cons, hPa, hQa]; omega
      · simp [List.countP_cons, hPa, hQa]; omega
      · exfalso; exact hdisj a ⟨hPa, hQa⟩
  exact hgen (List.finRange n)

theorem countFin_roots {R M T : Nat} (root : Fin R → Pair M T)
    (hdist : ∀ q1 q2, (root q1).1 = (root q2).1 → q1 = q2) :
    countFin (slotIsRoot root) = R := by
  unfold slotIsRoot
  exact countFin_image_inj (fun q => (root q).1) hdist

theorem countFin_false (n : Nat) : countFin (fun _ : Fin n => false) = 0 := by
  unfold countFin
  have : ∀ (l : List (Fin n)), l.countP (fun _ => false) = 0 := by
    intro l; induction l with | nil => rfl | cons _ t ih => simp [List.countP_cons, ih]
  exact this _

theorem countFin_true (n : Nat) : countFin (fun _ : Fin n => true) = n := by
  unfold countFin; simp [List.length_finRange]

/-- Pick a subset of `Fin n` of exact size `k` avoiding a predicate `Avoid` whenever `countFin Avoid + k <= n`. -/
theorem exists_subset_avoiding {n : Nat} (Avoid : Fin n → Bool) :
    ∀ k, countFin Avoid + k ≤ n →
      ∃ X : Fin n → Bool, countFin X = k ∧ ∀ x, X x = true → Avoid x = false := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => false, countFin_false n, fun _ h => by simp at h⟩
  | succ k ih =>
    intro hle
    rcases ih (by omega) with ⟨X, hXc, hXav⟩
    have hdisj : ∀ x, ¬ (Avoid x = true ∧ X x = true) := by
      intro x ⟨ha, hx⟩; have := hXav x hx; rw [ha] at this; simp at this
    have hlt : countFin (fun x => Avoid x || X x) < n := by
      rw [countFin_disjoint_union _ _ hdisj, hXc]; omega
    rcases exists_of_countFin_lt hlt with ⟨x0, hx0⟩
    have hAx0 : Avoid x0 = false := by
      cases h : Avoid x0 <;> simp_all
    have hXx0 : X x0 = false := by
      cases h : X x0 <;> simp_all
    refine ⟨fun x => if x == x0 then true else X x, ?_, ?_⟩
    · rw [countFin_update_true _ _ hXx0, hXc]
    · intro x hx
      by_cases hxx : x = x0
      · subst hxx; exact hAx0
      · have hbf : (x == x0) = false := beq_false_of_ne hxx
        simp [hbf] at hx
        exact hXav x hx

/-! ### Part 1: Basic Reader-Pinning Lower Bound (M >= R + f + 1) -/

/--
  Inductive construction of `i` paused readers pinning `i` distinct displaced nonroot slots,
  optionally restricting readers to nondesignated clients (`c.val >= d`) when `i <= B - d`.
-/
theorem build_pinned_readers_filtered {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d) (q0 : Fin R) (minClient : Nat) :
    ∀ i, i ≤ f → minClient + i < B →
      ∃ (s : I.State) (pad : Fin B → Bool),
        countFin pad = i ∧
        (∀ c, pad c = true → minClient ≤ c.val) ∧
        (∀ c, I.paused s c = pad c) ∧
        (∀ c, I.parked s c = none) ∧
        (∀ c, pad c = true → ∃ x, I.pinned s c = some x) ∧
        (∀ c, pad c = false → I.pinned s c = none) ∧
        (∀ c1 c2 x, pad c1 = true → pad c2 = true →
          I.pinned s c1 = some x → I.pinned s c2 = some x → c1 = c2) ∧
        countFin (slotPinned (I.pinned s)) = i ∧
        (∀ x, slotPinned (I.pinned s) x = true → slotIsRoot (I.root s) x = false) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    refine ⟨I.init, fun _ => false, countFin_false B, fun _ h => by simp at h,
            I.init_no_paused, I.init_no_parked, fun _ h => by simp at h,
            fun c _ => I.init_no_pinned c, fun _ _ _ h => by simp at h, ?_, ?_⟩
    · have heq : slotPinned (I.pinned I.init) = fun _ => false := by
        funext x; unfold slotPinned
        cases h : (List.finRange B).any (fun c => I.pinned I.init c == some x)
        · rfl
        · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
          rw [I.init_no_pinned c] at hc; simp at hc
      rw [heq, countFin_false]
    · intro x hx
      unfold slotPinned at hx
      rcases List.any_eq_true.mp hx with ⟨c, _, hc⟩
      rw [I.init_no_pinned c] at hc; simp at hc
  | succ i ih =>
    intro hle hltB_min
    rcases ih (by omega) (by omega) with
      ⟨s, pad, hpad_cnt, hpad_min, hpaused_eq, hparked, hpad_some, hpad_none, hpad_inj, hpin_cnt, hpin_disj⟩
    -- Pick an idle client c_read with minClient <= c_read.val
    let blocked : Fin B → Bool := fun c => decide (c.val < minClient) || pad c
    have hcnt_lt : countFin (fun c : Fin B => decide (c.val < minClient)) ≤ minClient := by
      have hsub : ∀ (c : Fin B), decide (c.val < minClient) = true →
          (List.finRange minClient).any (fun k => k.val == c.val) = true := by
        intro c hc
        have hlt : c.val < minClient := of_decide_eq_true hc
        exact List.any_eq_true.mpr ⟨⟨c.val, hlt⟩, mem_finRange_self _, by simp⟩
      have hm := countFin_mono hsub
      -- Upper bound by minClient
      have hbound : ∀ (l : List (Fin minClient)),
          countFin (fun c : Fin B => l.any (fun k => k.val == c.val)) ≤ l.length := by
        intro l; induction l with
        | nil => simp [countFin_false]
        | cons k t iht =>
          have hle1 : countFin (fun c : Fin B => (k :: t).any (fun k' => k'.val == c.val)) ≤
              countFin (fun c : Fin B => decide (k.val = c.val)) +
              countFin (fun c : Fin B => t.any (fun k' => k'.val == c.val)) := by
            have h1 := countFin_union_le (fun c : Fin B => decide (k.val = c.val))
              (fun c : Fin B => t.any (fun k' => k'.val == c.val))
            have h2 : countFin (fun c : Fin B => (k :: t).any (fun k' => k'.val == c.val)) ≤
                countFin (fun c : Fin B => decide (k.val = c.val) || t.any (fun k' => k'.val == c.val)) := by
              apply countFin_mono; intro c hc
              simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
              exact hc
            omega
          have hsingle : countFin (fun c : Fin B => decide (k.val = c.val)) ≤ 1 := by
            by_cases hkB : k.val < B
            · let ck : Fin B := ⟨k.val, hkB⟩
              have heq : (fun c : Fin B => decide (k.val = c.val)) =
                  (fun c : Fin B => if c == ck then true else false) := by
                funext c; by_cases hck : c = ck
                · subst hck; simp [ck]
                · have hne : k.val ≠ c.val := fun h => hck (Fin.ext h.symm)
                  simp [beq_false_of_ne hck, hne]
              rw [heq, countFin_update_true _ _ rfl, countFin_false]; omega
            · have heq : (fun c : Fin B => decide (k.val = c.val)) = fun _ => false := by
                funext c; have : k.val ≠ c.val := by omega
                simp [this]
              rw [heq, countFin_false]; omega
          simp only [List.length_cons]; omega
      have hbr := hbound (List.finRange minClient)
      rw [List.length_finRange] at hbr
      omega
    have hblk_lt : countFin blocked < B := by
      have hu := countFin_union_le (fun c : Fin B => decide (c.val < minClient)) pad
      change countFin (fun c : Fin B => decide (c.val < minClient) || pad c) < B
      omega
    rcases exists_of_countFin_lt hblk_lt with ⟨c_read, hcr_ok⟩
    have hcr_min : minClient ≤ c_read.val := by
      have : decide (c_read.val < minClient) = false := by
        cases h : decide (c_read.val < minClient) <;> simp_all [blocked]
      have : ¬ (c_read.val < minClient) := of_decide_eq_false this
      omega
    have hcr_notpad : pad c_read = false := by
      cases h : pad c_read <;> simp_all [blocked]
    have hcr_idle : I.paused s c_read = false := by rw [hpaused_eq c_read, hcr_notpad]
    have hp_cnt : countFin (I.paused s) = i := by
      have : I.paused s = pad := funext hpaused_eq
      rw [this, hpad_cnt]
    rcases I.pinReader s q0 c_read hcr_idle (by omega) with
      ⟨s1, hroot1, hpaused1, hpinned1, hparked1⟩
    let pad' : Fin B → Bool := fun c => if c == c_read then true else pad c
    have hpad'_cnt : countFin pad' = i + 1 := by
      rw [countFin_update_true _ _ hcr_notpad, hpad_cnt]
    have hpaused1_eq : ∀ c, I.paused s1 c = pad' c := by
      intro c; rw [hpaused1 c, hpaused_eq c]
    have hp1_cnt : countFin (I.paused s1) = i + 1 := by
      have : I.paused s1 = pad' := funext hpaused1_eq
      rw [this, hpad'_cnt]
    have hltB1 : countFin (I.paused s1) < B := by have := I.hB; omega
    rcases exists_of_countFin_lt hltB1 with ⟨c_move, hm_idle⟩
    rcases I.soloMove s1 q0 c_move hm_idle (by omega) with
      ⟨s2, hother, _, _, hnotpin, _, _, hpaused2, hpinned2, hparked2⟩
    have hnot_old : slotPinned (I.pinned s) (I.root s q0).1 = false := by
      cases h : slotPinned (I.pinned s) (I.root s q0).1
      · rfl
      · exfalso
        have hdis := hpin_disj _ h
        have hisr : slotIsRoot (I.root s) (I.root s q0).1 = true :=
          List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by simp⟩
        rw [hisr] at hdis; simp at hdis
    refine ⟨s2, pad', hpad'_cnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      by_cases hcc : c = c_read
      · subst hcc; exact hcr_min
      · simp [pad', hcc] at hc; exact hpad_min c hc
    · intro c; rw [hpaused2, hpaused1_eq c]
    · intro c; rw [hparked2, hparked1, hparked c]
    · intro c hc
      rw [hpinned2, hpinned1 c]
      by_cases hcc : c = c_read
      · subst hcc; simp
      · simp [pad', hcc] at hc ⊢; exact hpad_some c hc
    · intro c hc
      rw [hpinned2, hpinned1 c]
      by_cases hcc : c = c_read
      · subst hcc; simp [pad'] at hc
      · simp [pad', hcc] at hc ⊢; exact hpad_none c hc
    · intro c1 c2 x h1 h2 hx1 hx2
      rw [hpinned2, hpinned1 c1] at hx1
      rw [hpinned2, hpinned1 c2] at hx2
      by_cases hc1 : c1 = c_read <;> by_cases hc2 : c2 = c_read
      · rw [hc1, hc2]
      · subst c1
        simp at hx1; simp [hc2] at hx2; simp [pad', hc2] at h2
        exfalso
        have hpins : slotPinned (I.pinned s) x = true :=
          List.any_eq_true.mpr ⟨c2, mem_finRange_self c2, beq_iff_eq.mpr hx2⟩
        rw [← hx1, hnot_old] at hpins; simp at hpins
      · subst c2
        simp at hx2; simp [hc1] at hx1; simp [pad', hc1] at h1
        exfalso
        have hpins : slotPinned (I.pinned s) x = true :=
          List.any_eq_true.mpr ⟨c1, mem_finRange_self c1, beq_iff_eq.mpr hx1⟩
        rw [← hx2, hnot_old] at hpins; simp at hpins
      · simp [hc1] at hx1; simp [hc2] at hx2
        simp [pad', hc1] at h1; simp [pad', hc2] at h2
        exact hpad_inj c1 c2 x h1 h2 hx1 hx2
    · have hpin_eq : slotPinned (I.pinned s2) =
          (fun x => if x == (I.root s q0).1 then true else slotPinned (I.pinned s) x) := by
        funext x; rw [hpinned2]; unfold slotPinned
        by_cases hx : x = (I.root s q0).1
        · subst hx; simp only [beq_self_eq_true, ↓reduceIte]
          exact List.any_eq_true.mpr ⟨c_read, mem_finRange_self c_read, by rw [hpinned1 c_read]; simp⟩
        · have hxb : (x == (I.root s q0).1) = false := beq_false_of_ne hx
          simp only [hxb, Bool.false_eq_true, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨c, hc, hpc⟩; rw [hpinned1 c] at hpc
            by_cases hcr : c = c_read
            · subst hcr; simp at hpc; exact absurd hpc.symm hx
            · simp [beq_false_of_ne hcr] at hpc; exact ⟨c, hc, hpc⟩
          · rintro ⟨c, hc, hpc⟩; refine ⟨c, hc, ?_⟩; rw [hpinned1 c]
            by_cases hcr : c = c_read
            · subst c; exfalso
              have := I.pinned_implies_paused s c_read x hpc; rw [hcr_idle] at this; simp at this
            · simp [beq_false_of_ne hcr, hpc]
      rw [hpin_eq, countFin_update_true _ _ hnot_old, hpin_cnt]
    · intro x hx
      cases hroot2 : slotIsRoot (I.root s2) x
      · rfl
      · exfalso
        unfold slotIsRoot at hroot2
        rcases List.any_eq_true.mp hroot2 with ⟨q, _, hq⟩
        have hqx : (I.root s2 q).1 = x := beq_iff_eq.mp hq
        rw [hpinned2] at hx
        by_cases hqq0 : q = q0
        · subst hqq0; rw [hqx, hx] at hnotpin; simp at hnotpin
        · rw [hother q hqq0, hroot1] at hqx
          have hne0 : x ≠ (I.root s q0).1 := fun heq => hqq0 (I.roots_distinct s q q0 (hqx.trans heq))
          unfold slotPinned at hx
          rcases List.any_eq_true.mp hx with ⟨c, _, hpc⟩
          rw [hpinned1 c] at hpc
          by_cases hcr : c = c_read
          · subst hcr; simp at hpc; exact hne0 hpc.symm
          · simp [beq_false_of_ne hcr] at hpc
            have hpins : slotPinned (I.pinned s) x = true :=
              List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hpc⟩
            have hnotr := hpin_disj x hpins
            have hisr : slotIsRoot (I.root s) x = true :=
              List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
            rw [hisr] at hnotr; simp at hnotr

/-- **Basic Lower Bound (§3):** M < R + f + 1 is impossible. -/
theorem basic_lower_bound {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d) (hM : M < R + f + 1) : False := by
  let q0 : Fin R := ⟨0, I.hR⟩
  rcases build_pinned_readers_filtered I q0 0 f (Nat.le_refl f) (by have := I.hB; omega) with
    ⟨s, pad, hpad_cnt, _, hpaused_eq, _, _, _, _, hpin_cnt, hpin_disj⟩
  have hp_cnt : countFin (I.paused s) = f := by
    have : I.paused s = pad := funext hpaused_eq
    rw [this, hpad_cnt]
  have hltB : countFin (I.paused s) < B := by have := I.hB; omega
  rcases exists_of_countFin_lt hltB with ⟨c_move, hm_idle⟩
  rcases I.soloMove s q0 c_move hm_idle (by omega) with
    ⟨s', _, _, hnotroot, hnotpin, _, _, _, _, _⟩
  let U : Fin M → Bool := fun x => slotIsRoot (I.root s) x || slotPinned (I.pinned s) x
  have hdisj : ∀ x, ¬ (slotIsRoot (I.root s) x = true ∧ slotPinned (I.pinned s) x = true) := by
    intro x ⟨hr, hp⟩; have := hpin_disj x hp; rw [hr] at this; simp at this
  have hU_cnt : countFin U = R + f := by
    rw [countFin_disjoint_union _ _ hdisj, countFin_roots _ (I.roots_distinct s), hpin_cnt]
  let j := (I.root s' q0).1
  have hj_out : U j = false := by
    show (slotIsRoot (I.root s) j || slotPinned (I.pinned s) j) = false
    rw [hnotroot, hnotpin]; rfl
  have hle := countFin_insert_strict j (P := U) (Q := fun _ => true) (fun _ _ => rfl) hj_out rfl
  rw [countFin_true] at hle
  omega

/-! ### Part 2: Adaptive Fixed-Set Adversary (§3.2) & Reader Padding (§3.3) -/

/--
  Adversary Stage Invariant at a reachable cut `s` (§3.2 & §3.3 unified).
  `pad` is a fixed set of `padCount` nondesignated padding readers (`padCount = 0` for §3.2,
  `padCount = f - d` for §3.3).
-/
structure StageInv {R M T f B d : Nat} (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount i : Nat) (s : I.State) : Prop where
  X_size : countFin X = k
  X_disj_other_roots : ∀ x, X x = true → slotIsOtherRoot (I.root s) q0 x = false
  pad_size : countFin pad = padCount
  pad_all_pinned : ∀ c, pad c = true → ∃ x, I.pinned s c = some x
  pad_disj_X : ∀ c x, pad c = true → I.pinned s c = some x → X x = false
  pad_disj_roots : ∀ c x, pad c = true → I.pinned s c = some x → slotIsRoot (I.root s) x = false
  pad_inj : ∀ c1 c2 x, pad c1 = true → pad c2 = true →
    I.pinned s c1 = some x → I.pinned s c2 = some x → c1 = c2
  pad_nondesignated : ∀ c, pad c = true → d ≤ c.val
  no_extra_readers : ∀ c, pad c = false → I.pinned s c = none
  parked_count : countFin (isParkedOn (I.parked s)) = i
  paused_eq : ∀ c, I.paused s c = (pad c || isParkedOn (I.parked s) c)
  parked_exp_in_X : ∀ c h j, I.parked s c = some (h, j) → X h.1 = true
  parked_exp_displaced : ∀ c h j, I.parked s c = some (h, j) → h ≠ I.root s q0
  parked_exp_distinct : ∀ c1 c2 h1 h2 j1 j2,
    I.parked s c1 = some (h1, j1) → I.parked s c2 = some (h2, j2) → h1 = h2 → c1 = c2
  parked_tgt_outside_X : ∀ c h j, I.parked s c = some (h, j) → X j = false
  parked_tgt_disj_roots : ∀ c h j, I.parked s c = some (h, j) → slotIsRoot (I.root s) j = false
  parked_tgt_disj_pad : ∀ c h j, I.parked s c = some (h, j) → slotPinned (I.pinned s) j = false
  parked_tgt_distinct : ∀ c1 c2 h1 h2 j1 j2,
    I.parked s c1 = some (h1, j1) → I.parked s c2 = some (h2, j2) → j1 = j2 → c1 = c2

theorem stageInv_paused_count {R M T f B d : Nat} {I : AdversaryInterface R M T f B d}
    {q0 : Fin R} {X : Fin M → Bool} {pad : Fin B → Bool} {k padCount i : Nat} {s : I.State}
    (inv : StageInv I q0 X pad k padCount i s) :
    countFin (I.paused s) = padCount + i := by
  have heq : I.paused s = fun c => pad c || isParkedOn (I.parked s) c := funext inv.paused_eq
  rw [heq]
  have hdisj : ∀ c, ¬ (pad c = true ∧ isParkedOn (I.parked s) c = true) := by
    intro c ⟨hpad, hpark⟩
    rcases inv.pad_all_pinned c hpad with ⟨x, hx⟩
    cases hp : I.parked s c with
    | none => simp [isParkedOn, hp] at hpark
    | some p => exact I.pinned_parked_disjoint s c ⟨by simp [hx], by simp [hp]⟩
  rw [countFin_disjoint_union _ _ hdisj, inv.pad_size, inv.parked_count]

/-- Helper: release all temporary readers in `temp` (leaving `pad` and `parked` untouched). -/
theorem release_temp_readers {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (pad : Fin B → Bool) :
    ∀ (t : Nat) (s : I.State) (temp : Fin B → Bool),
      countFin temp = t →
      (∀ c, temp c = true → ∃ x, I.pinned s c = some x) →
      (∀ c, pad c = false → temp c = false → I.pinned s c = none) →
      (∀ c, ¬ (temp c = true ∧ (pad c = true ∨ isParkedOn (I.parked s) c = true))) →
      (∀ c, I.paused s c = (pad c || isParkedOn (I.parked s) c || temp c)) →
      ∃ s' : I.State,
        I.root s' = I.root s ∧
        I.parked s' = I.parked s ∧
        (∀ c, pad c = true → I.pinned s' c = I.pinned s c) ∧
        (∀ c, pad c = false → I.pinned s' c = none) ∧
        (∀ c, I.paused s' c = (pad c || isParkedOn (I.parked s) c)) := by
  intro t
  induction t with
  | zero =>
    intro s temp hcnt _ hnoex _ hpaused
    have htf : ∀ c, temp c = false := by
      intro c; cases h : temp c
      · rfl
      · exfalso
        have hpos : 0 < countFin temp := by
          have := countFin_insert_strict c (P := fun _ => false) (Q := temp)
            (fun _ h => by simp at h) rfl h
          rw [countFin_false] at this; omega
        omega
    refine ⟨s, rfl, rfl, fun _ _ => rfl, fun c hc => hnoex c hc (htf c), ?_⟩
    intro c; rw [hpaused c, htf c, Bool.or_false]
  | succ t ih =>
    intro s temp hcnt hsome hnoex hdisj hpaused
    rcases exists_of_countFin_pos (by omega : 0 < countFin temp) with ⟨c0, hc0⟩
    rcases hsome c0 hc0 with ⟨x0, hx0⟩
    rcases I.releaseReader s c0 x0 hx0 with ⟨s1, hroot1, hpaused1, hpinned1, hparked1⟩
    let temp' : Fin B → Bool := fun c => if c == c0 then false else temp c
    have ht'_cnt : countFin temp' = t := by
      have h1 := countFin_update_false temp c0 hc0; change countFin temp' + 1 = countFin temp at h1; omega
    have hnot_pad0 : pad c0 = false := by
      cases h : pad c0; rfl; exfalso; exact hdisj c0 ⟨hc0, Or.inl h⟩
    have hnot_pk0 : isParkedOn (I.parked s) c0 = false := by
      cases h : isParkedOn (I.parked s) c0; rfl; exfalso; exact hdisj c0 ⟨hc0, Or.inr h⟩
    rcases ih s1 temp' ht'_cnt
      (fun c hc => by
        by_cases hcc : c = c0
        · subst hcc; simp [temp'] at hc
        · simp [temp', hcc] at hc
          rcases hsome c hc with ⟨x, hx⟩
          exact ⟨x, by rw [hpinned1 c]; simp [beq_false_of_ne hcc, hx]⟩)
      (fun c hnp hnt => by
        rw [hpinned1 c]
        by_cases hcc : c = c0
        · subst hcc; simp
        · simp [temp', hcc] at hnt ⊢
          exact hnoex c hnp hnt)
      (fun c ⟨h1, h2⟩ => by
        rw [hparked1] at h2
        by_cases hcc : c = c0
        · subst hcc; simp [temp'] at h1
        · simp [temp', hcc] at h1
          exact hdisj c ⟨h1, h2⟩)
      (fun c => by
        rw [hpaused1 c, hparked1]
        by_cases hcc : c = c0
        · subst hcc; simp [temp', hnot_pad0, hnot_pk0]
        · simp [temp', hcc, hpaused c])
      with ⟨s', hr', hpk', hpad_pin', hno_pin', hpau'⟩
    refine ⟨s', hr'.trans hroot1, hpk'.trans hparked1, ?_, hno_pin', by rw [← hparked1]; exact hpau'⟩
    intro c hc
    rw [hpad_pin' c hc, hpinned1 c]
    have hne : c ≠ c0 := fun heq => by rw [heq, hnot_pad0] at hc; simp at hc
    simp [beq_false_of_ne hne]

/-- All `k * T` identities inside `X` are forbidden at stage `i = k * T` when `root s q0` is outside `X`. -/
theorem all_X_identities_forbidden {R M T f B d : Nat}
    {I : AdversaryInterface R M T f B d}
    {q0 : Fin R} {X : Fin M → Bool} {pad : Fin B → Bool} {k padCount : Nat} {s : I.State}
    (inv : StageInv I q0 X pad k padCount (k * T) s)
    (hcur_out : X (I.root s q0).1 = false)
    (j : Fin M) (b : Fin T) (hjX : X j = true) :
    identityForbidden (I.parked s) (I.root s q0) (j, b) = true := by
  cases hfalse : identityForbidden (I.parked s) (I.root s q0) (j, b)
  case true => rfl
  case false =>
  exfalso
  have hno_c : ∀ c tgt, I.parked s c ≠ some ((j, b), tgt) := by
    intro c tgt hpc
    have hne : ((j, b) != I.root s q0) = true := by
      cases heq : ((j, b) == I.root s q0)
      · simp [bne, heq]
      · exfalso
        have h1 : j = (I.root s q0).1 := congrArg Prod.fst (beq_iff_eq.mp heq)
        rw [h1, hcur_out] at hjX; simp at hjX
    have hforb : identityForbidden (I.parked s) (I.root s q0) (j, b) = true :=
      List.any_eq_true.mpr ⟨c, mem_finRange_self c, by simp [hpc, hne]⟩
    rw [hforb] at hfalse; simp at hfalse
  let isExp : Fin M → Fin T → Bool := fun x t =>
    (List.finRange B).any (fun c =>
      match I.parked s c with | some (h, _) => h == (x, t) | none => false)
  have hsum_le : ∀ (l : List (Fin M)) (init : Nat), l.Nodup →
      l.foldl (fun acc x => acc + countFin (isExp x)) init ≤
        init + l.countP X * T - (if j ∈ l then 1 else 0) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons a tail ih =>
      intro init hnd'
      have hnd2 := List.nodup_cons.mp hnd'
      have step := ih (init + countFin (isExp a)) hnd2.2
      simp only [List.foldl_cons, List.countP_cons]
      by_cases haj : a = j
      · subst haj
        have hnotmem : a ∉ tail := hnd2.1
        have hmem : a ∈ a :: tail := List.mem_cons_self _ _
        simp only [hjX, ↓reduceIte, hmem, hnotmem] at step ⊢
        have hisExp_false : isExp a b = false := by
          unfold isExp
          cases h : (List.finRange B).any (fun c =>
            match I.parked s c with | some (h, _) => h == (a, b) | none => false)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
            cases hpc : I.parked s c with
            | none => rw [hpc] at hc; simp at hc
            | some p =>
              rw [hpc] at hc; simp at hc
              exact hno_c c p.2 (by rw [hpc]; exact congrArg some (Prod.ext hc rfl))
        have hltT : countFin (isExp a) + 1 ≤ T := by
          have h1 := countFin_insert_strict b (P := isExp a) (Q := fun _ => true)
            (fun _ _ => rfl) hisExp_false rfl
          rw [countFin_true] at h1; exact h1
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hmem_iff : (j ∈ a :: tail) ↔ (j ∈ tail) := by simp [List.mem_cons, Ne.symm haj]
        cases hXa : X a
        · have hzero : countFin (isExp a) = 0 := by
            unfold countFin
            have hz : ∀ (lt : List (Fin T)), lt.countP (isExp a) = 0 := by
              intro lt; induction lt with
              | nil => rfl
              | cons t0 ts iht =>
                have hf : isExp a t0 = false := by
                  unfold isExp
                  cases h : (List.finRange B).any (fun c =>
                    match I.parked s c with | some (h, _) => h == (a, t0) | none => false)
                  · rfl
                  · exfalso
                    rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
                    cases hpc : I.parked s c with
                    | none => rw [hpc] at hc; simp at hc
                    | some p =>
                      rw [hpc] at hc; simp at hc
                      have hXin := inv.parked_exp_in_X c p.1 p.2 hpc
                      have hpa : p.1.1 = a := congrArg Prod.fst hc
                      rw [hpa, hXa] at hXin; simp at hXin
                simp [List.countP_cons, hf, iht]
            exact hz _
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [hzero, Nat.add_zero] at step ⊢
          by_cases hjt : j ∈ tail
          · simp [hmem_iff, hjt] at step ⊢; omega
          · simp [hmem_iff, hjt] at step ⊢; omega
        · have hleT : countFin (isExp a) ≤ T := countFin_le T (isExp a)
          simp only [↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]
          by_cases hjt : j ∈ tail <;> simp [hmem_iff, hjt] at step ⊢ <;> omega
  let countClientHits : List (Fin B) → Nat := fun lc =>
    (List.finRange M).foldl (fun acc x =>
      acc + countFin (fun t => lc.any (fun c =>
        match I.parked s c with | some (h, _) => h == (x, t) | none => false))) 0
  have hshift : ∀ (l : List (Fin M)) (g : Fin M → Nat) (a : Nat),
      l.foldl (fun acc y => acc + g y) (a + 1) = l.foldl (fun acc y => acc + g y) a + 1 := by
    intro l g; induction l with
    | nil => intro a; rfl
    | cons y ys ihy =>
      intro a; simp only [List.foldl_cons]
      have : a + 1 + g y = (a + g y) + 1 := by omega
      rw [this, ihy]
  have hclient : ∀ (lc : List (Fin B)), lc.Nodup →
      lc.countP (isParkedOn (I.parked s)) ≤ countClientHits lc := by
    intro lc hnd; induction lc with
    | nil => simp [countClientHits]
    | cons c tail ih =>
      have hnd' := List.nodup_cons.mp hnd
      have ih' := ih hnd'.2
      cases hpc : I.parked s c with
      | none =>
        have hf : isParkedOn (I.parked s) c = false := by simp [isParkedOn, hpc]
        simp only [List.countP_cons, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat), i1 ≤ i2 →
            lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
              match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
            lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
              match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i2 := by
          intro lm; induction lm with
          | nil => intro i1 i2 h12; exact h12
          | cons x xs ihx =>
            intro i1 i2 h12; simp only [List.foldl_cons]; apply ihx
            have hm : countFin (fun t => tail.any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false)) ≤
              countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false)) :=
              countFin_mono (fun t ht => by simp [List.any_cons, ht])
            omega
        have := hfold (List.finRange M) 0 0 (Nat.le_refl 0)
        unfold countClientHits at *; omega
      | some p =>
        rcases p with ⟨⟨x0, t0⟩, j0⟩
        have ht : isParkedOn (I.parked s) c = true := by simp [isParkedOn, hpc]
        simp only [List.countP_cons, ht, ↓reduceIte]
        have hnew : tail.any (fun c' =>
            match I.parked s c' with | some (h, _) => h == (x0, t0) | none => false) = false := by
          cases h : tail.any (fun c' =>
            match I.parked s c' with | some (h, _) => h == (x0, t0) | none => false)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨c', hc't, hc'eq⟩
            cases hpc' : I.parked s c' with
            | none => rw [hpc'] at hc'eq; simp at hc'eq
            | some p' =>
              rw [hpc'] at hc'eq; simp at hc'eq
              exact hnd'.1 (inv.parked_exp_distinct c' c p'.1 (x0, t0) p'.2 j0 hpc' hpc hc'eq ▸ hc't)
        have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat),
            (x0 ∈ lm → lm.Nodup → i1 ≤ i2 →
              lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i1 + 1 ≤
              lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i2) ∧
            (i1 ≤ i2 →
              lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
              lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false))) i2) := by
          intro lm; induction lm with
          | nil => intro i1 i2; exact ⟨fun h => by simp at h, fun h => h⟩
          | cons x xs ihx =>
            intro i1 i2
            have hm : countFin (fun t => tail.any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false)) ≤
              countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s c' with | some (h, _) => h == (x, t) | none => false)) :=
              countFin_mono (fun t ht => by simp [List.any_cons, ht])
            constructor
            · intro hmem hndm h12
              have hndm' := List.nodup_cons.mp hndm
              simp only [List.foldl_cons]
              cases List.mem_cons.mp hmem with
              | inl hxx0 =>
                subst x
                have hstrict : countFin (fun t => tail.any (fun c' =>
                    match I.parked s c' with | some (h, _) => h == (x0, t) | none => false)) + 1 ≤
                  countFin (fun t => (c :: tail).any (fun c' =>
                    match I.parked s c' with | some (h, _) => h == (x0, t) | none => false)) :=
                  countFin_insert_strict t0 (fun t ht => by simp [List.any_cons, ht]) hnew (by simp only [List.any_cons, hpc, Bool.or_eq_true, beq_iff_eq]; left; trivial)
                have hmon2 := (ihx (i1 + countFin (fun t => tail.any (fun c' =>
                    match I.parked s c' with | some (h, _) => h == (x0, t) | none => false)) + 1)
                  (i2 + countFin (fun t => (c :: tail).any (fun c' =>
                    match I.parked s c' with | some (h, _) => h == (x0, t) | none => false)))).2 (by omega)
                rw [hshift] at hmon2; exact hmon2
              | inr hxsm => exact (ihx _ _).1 hxsm hndm'.2 (by omega)
            · intro h12; simp only [List.foldl_cons]; exact (ihx _ _).2 (by omega)
        have hstep := (hfold (List.finRange M) 0 0).1 (mem_finRange_self x0) (nodup_finRange_self M) (Nat.le_refl 0)
        unfold countClientHits at *; omega
  have hsum_ge := hclient (List.finRange B) (nodup_finRange_self B)
  have hle := hsum_le (List.finRange M) 0 (nodup_finRange_self M)
  have hmemj : j ∈ List.finRange M := mem_finRange_self j
  simp only [hmemj, ↓reduceIte, Nat.zero_add] at hle
  have hXcnt : (List.finRange M).countP X = k := inv.X_size
  rw [hXcnt] at hle
  have hpcnt : countFin (isParkedOn (I.parked s)) = k * T := inv.parked_count
  have hkpos : 1 ≤ k := by
    have h1 := countFin_insert_strict j (P := fun _ => false) (Q := X) (fun _ h => by simp at h) rfl hjX
    rw [countFin_false] at h1; rw [inv.X_size] at h1; omega
  have hpos : 1 ≤ k * T := Nat.mul_pos hkpos I.hT
  change countFin (isParkedOn (I.parked s)) ≤ (List.finRange M).foldl (fun acc x => acc + countFin (isExp x)) 0 at hsum_ge
  omega

/--
  Temporary-pinning state used during `forceEntry` (§3.2):
  `temp` holds `t <= n = f - padCount - i` temporary outside readers.
-/
structure EntryCut {R M T f B d : Nat} (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount i : Nat) (s0 s : I.State) (temp : Fin B → Bool) : Prop where
  temp_disj : ∀ c, ¬ (temp c = true ∧ (pad c = true ∨ isParkedOn (I.parked s) c = true))
  temp_ok : ∀ c, temp c = true → ∃ x, I.pinned s c = some x ∧ X x = false ∧
    slotIsRoot (I.root s) x = false ∧ slotReserved (I.parked s) x = false
  temp_inj : ∀ c1 c2 x, temp c1 = true → temp c2 = true →
    I.pinned s c1 = some x → I.pinned s c2 = some x → c1 = c2
  temp_pad_disj : ∀ c1 c2 x, temp c1 = true → pad c2 = true →
    I.pinned s c1 = some x → I.pinned s c2 = some x → False
  no_extra : ∀ c, pad c = false → temp c = false → I.pinned s c = none
  paused_eq : ∀ c, I.paused s c = (pad c || isParkedOn (I.parked s) c || temp c)
  other_roots : ∀ q, q ≠ q0 → I.root s q = I.root s0 q
  parked_eq : I.parked s = I.parked s0
  pad_pin_eq : ∀ c, pad c = true → I.pinned s c = I.pinned s0 c
  pad_disj_roots : ∀ c x, pad c = true → I.pinned s c = some x → slotIsRoot (I.root s) x = false
  parked_tgt_disj_roots : ∀ c h j, I.parked s c = some (h, j) → slotIsRoot (I.root s) j = false
  parked_exp_displaced : ∀ c h j, I.parked s c = some (h, j) → h ≠ I.root s q0

/-- Helper: count of `slotPinned` in an `EntryCut` is `padCount + countFin temp`. -/
theorem entryCut_pinned_count {R M T f B d : Nat} {I : AdversaryInterface R M T f B d}
    {q0 : Fin R} {X : Fin M → Bool} {pad : Fin B → Bool} {k padCount i : Nat} {s0 s : I.State}
    {temp : Fin B → Bool}
    (inv : StageInv I q0 X pad k padCount i s0)
    (ec : EntryCut I q0 X pad k padCount i s0 s temp) :
    countFin (slotPinned (I.pinned s)) = padCount + countFin temp := by
  let Ppad : Fin M → Bool := fun x => (List.finRange B).any (fun c => pad c && (I.pinned s c == some x))
  let Ptmp : Fin M → Bool := fun x => (List.finRange B).any (fun c => temp c && (I.pinned s c == some x))
  have hpeq : slotPinned (I.pinned s) = fun x => Ppad x || Ptmp x := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [slotPinned, Ppad, Ptmp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨c, hc, hpc⟩
      by_cases hp1 : pad c = true
      · exact Or.inl ⟨c, hc, hp1, hpc⟩
      · by_cases ht1 : temp c = true
        · exact Or.inr ⟨c, hc, ht1, hpc⟩
        · have := ec.no_extra c (by cases h : pad c <;> simp_all) (by cases h : temp c <;> simp_all)
          rw [this] at hpc; simp at hpc
    · rintro (⟨c, hc, _, hpc⟩ | ⟨c, hc, _, hpc⟩) <;> exact ⟨c, hc, hpc⟩
  have hdisj_pt : ∀ x, ¬ (Ppad x = true ∧ Ptmp x = true) := by
    intro x ⟨hp1, ht1⟩
    rcases List.any_eq_true.mp hp1 with ⟨c1, _, h1⟩
    rcases List.any_eq_true.mp ht1 with ⟨c2, _, h2⟩
    rcases Bool.and_eq_true_iff.mp h1 with ⟨hp1', hpc1⟩
    rcases Bool.and_eq_true_iff.mp h2 with ⟨ht1', hpc2⟩
    exact ec.temp_pad_disj c2 c1 x ht1' hp1' (beq_iff_eq.mp hpc2) (beq_iff_eq.mp hpc1)
  have hsub_cnt : ∀ (S : Fin B → Bool),
      (∀ c, S c = true → ∃ x, I.pinned s c = some x) →
      (∀ c1 c2 x, S c1 = true → S c2 = true →
        I.pinned s c1 = some x → I.pinned s c2 = some x → c1 = c2) →
      countFin (fun x => (List.finRange B).any (fun c => S c && (I.pinned s c == some x))) = countFin S := by
    intro S hsome hinj
    have hgen : ∀ (lc : List (Fin B)), lc.Nodup →
        countFin (fun x => lc.any (fun c => S c && (I.pinned s c == some x))) = lc.countP S := by
      intro lc hnd; induction lc with
      | nil => simp [countFin_false]
      | cons c t ih =>
        have hnd' := List.nodup_cons.mp hnd; have ih' := ih hnd'.2
        cases hSc : S c
        · simp only [List.countP_cons, hSc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have heq : (fun x => (c :: t).any (fun c' => S c' && (I.pinned s c' == some x))) =
              (fun x => t.any (fun c' => S c' && (I.pinned s c' == some x))) := by
            funext x; simp [List.any_cons, hSc]
          rw [heq, ih']
        · simp only [List.countP_cons, hSc, ↓reduceIte]
          rcases hsome c hSc with ⟨x0, hx0⟩
          have hnot : (t.any (fun c' => S c' && (I.pinned s c' == some x0))) = false := by
            cases h : t.any (fun c' => S c' && (I.pinned s c' == some x0))
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c', hc't, hc'e⟩
              rcases Bool.and_eq_true_iff.mp hc'e with ⟨hSc', hx'⟩
              exact hnd'.1 (hinj c' c x0 hSc' hSc (beq_iff_eq.mp hx') hx0 ▸ hc't)
          have heq : (fun x => (c :: t).any (fun c' => S c' && (I.pinned s c' == some x))) =
              (fun x => if x == x0 then true else t.any (fun c' => S c' && (I.pinned s c' == some x))) := by
            funext x; simp only [List.any_cons, hSc, Bool.true_and, hx0]
            by_cases hxx : x = x0
            · subst hxx; simp
            · simp [beq_false_of_ne (fun h => hxx (Option.some.inj h).symm), beq_false_of_ne hxx]
          rw [heq, countFin_update_true _ _ hnot, ih']
    exact hgen (List.finRange B) (nodup_finRange_self B)
  rw [hpeq, countFin_disjoint_union _ _ hdisj_pt]
  rw [hsub_cnt pad
    (fun c hc => by rcases inv.pad_all_pinned c hc with ⟨x, hx⟩; exact ⟨x, by rw [ec.pad_pin_eq c hc, hx]⟩)
    (fun c1 c2 x h1 h2 hx1 hx2 => inv.pad_inj c1 c2 x h1 h2 (by rw [← ec.pad_pin_eq c1 h1]; exact hx1) (by rw [← ec.pad_pin_eq c2 h2]; exact hx2))]
  rw [hsub_cnt temp (fun c hc => by rcases ec.temp_ok c hc with ⟨x, hx, _⟩; exact ⟨x, hx⟩) ec.temp_inj]
  rw [inv.pad_size]

/-- Count of `slotReserved` under `StageInv` is `i`. -/
theorem stageInv_reserved_count {R M T f B d : Nat} {I : AdversaryInterface R M T f B d}
    {q0 : Fin R} {X : Fin M → Bool} {pad : Fin B → Bool} {k padCount i : Nat} {s : I.State}
    (inv : StageInv I q0 X pad k padCount i s) :
    countFin (slotReserved (I.parked s)) = i := by
  have hgen : ∀ (lc : List (Fin B)), lc.Nodup →
      countFin (fun x => lc.any (fun c => match I.parked s c with | some (_, j) => j == x | none => false)) =
        lc.countP (isParkedOn (I.parked s)) := by
    intro lc hnd; induction lc with
    | nil => simp [countFin_false]
    | cons c t ih =>
      have hnd' := List.nodup_cons.mp hnd; have ih' := ih hnd'.2
      cases hpc : I.parked s c with
      | none =>
        simp only [List.countP_cons, isParkedOn, hpc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have heq : (fun x => (c :: t).any (fun c' => match I.parked s c' with | some (_, j) => j == x | none => false)) =
            (fun x => t.any (fun c' => match I.parked s c' with | some (_, j) => j == x | none => false)) := by
          funext x; simp [List.any_cons, hpc]
        rw [heq, ih']
      | some p =>
        rcases p with ⟨h0, j0⟩
        simp only [List.countP_cons, isParkedOn, hpc, Option.isSome_some, ↓reduceIte]
        have hnot : (t.any (fun c' => match I.parked s c' with | some (_, j) => j == j0 | none => false)) = false := by
          cases h : t.any (fun c' => match I.parked s c' with | some (_, j) => j == j0 | none => false)
          · rfl
          · exfalso; rcases List.any_eq_true.mp h with ⟨c', hc't, hc'e⟩
            cases hpc' : I.parked s c' with
            | none => rw [hpc'] at hc'e; simp at hc'e
            | some p' =>
              rw [hpc'] at hc'e
              exact hnd'.1 (inv.parked_tgt_distinct c' c p'.1 h0 p'.2 j0 hpc' hpc (beq_iff_eq.mp hc'e) ▸ hc't)
        have heq : (fun x => (c :: t).any (fun c' => match I.parked s c' with | some (_, j) => j == x | none => false)) =
            (fun x => if x == j0 then true else t.any (fun c' => match I.parked s c' with | some (_, j) => j == x | none => false)) := by
          funext x; simp only [List.any_cons, hpc]
          by_cases hxj : x = j0
          · subst hxj; simp
          · simp [beq_false_of_ne (Ne.symm hxj), beq_false_of_ne hxj]
        rw [heq, countFin_update_true _ _ hnot, ih']
  exact (hgen (List.finRange B) (nodup_finRange_self B)).trans inv.parked_count

/-- Helper: paused count in an `EntryCut` is `padCount + i + countFin temp`. -/
theorem entryCut_paused_count {R M T f B d : Nat} {I : AdversaryInterface R M T f B d}
    {q0 : Fin R} {X : Fin M → Bool} {pad : Fin B → Bool} {k padCount i : Nat} {s0 s : I.State}
    {temp : Fin B → Bool}
    (inv : StageInv I q0 X pad k padCount i s0)
    (ec : EntryCut I q0 X pad k padCount i s0 s temp) :
    countFin (I.paused s) = padCount + i + countFin temp := by
  have heq : I.paused s = fun c => (pad c || isParkedOn (I.parked s) c) || temp c := funext ec.paused_eq
  rw [heq]
  have hd1 : ∀ c, ¬ ((pad c || isParkedOn (I.parked s) c) = true ∧ temp c = true) := by
    intro c ⟨h1, h2⟩
    cases hpa : pad c
    · simp [hpa] at h1; exact ec.temp_disj c ⟨h2, Or.inr h1⟩
    · exact ec.temp_disj c ⟨h2, Or.inl hpa⟩
  have hd2 : ∀ c, ¬ (pad c = true ∧ isParkedOn (I.parked s) c = true) := by
    intro c ⟨hpa, hpk⟩
    rw [ec.parked_eq] at hpk
    rcases inv.pad_all_pinned c hpa with ⟨x, hx⟩
    cases hp : I.parked s0 c with
    | none => simp [isParkedOn, hp] at hpk
    | some p => exact I.pinned_parked_disjoint s0 c ⟨by simp [hx], by simp [hp]⟩
  rw [countFin_disjoint_union _ _ hd1, countFin_disjoint_union _ _ hd2,
      inv.pad_size, ec.parked_eq, inv.parked_count]

/--
  **Force Entry Lemma (§3.2):**
  From `StageInv I q0 X pad k padCount i s0` with `M = R + f + k` and `padCount + i <= f`,
  forces `root q0` into `X` while preserving `StageInv` (releasing all temporary readers upon entry).
-/
theorem force_entry {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount i : Nat) (_hM : M = R + f + k) (hbi : padCount + i ≤ f)
    (s0 : I.State) (inv : StageInv I q0 X pad k padCount i s0) :
    ∃ s' : I.State, StageInv I q0 X pad k padCount i s' ∧ X (I.root s' q0).1 = true := by
  by_cases hin0 : X (I.root s0 q0).1 = true
  · exact ⟨s0, inv, hin0⟩
  · have hout0 : X (I.root s0 q0).1 = false := by cases h : X (I.root s0 q0).1 <;> simp_all
    let n := f - (padCount + i)
    -- Step helper: after soloMove from EntryCut (with temp unchanged), if new root is still outside X,
    -- or if it lands in X, we get an EntryCut (after checking X).
    have hloop : ∀ (rem : Nat) (s : I.State) (temp : Fin B → Bool),
        rem + countFin temp = n →
        EntryCut I q0 X pad k padCount i s0 s temp →
        X (I.root s q0).1 = false →
        ∃ (s_end : I.State) (temp_end : Fin B → Bool),
          EntryCut I q0 X pad k padCount i s0 s_end temp_end ∧
          X (I.root s_end q0).1 = true := by
      intro rem
      induction rem with
      | zero =>
        intro s temp hrem ec hcur_out
        have hp_cnt := entryCut_paused_count inv ec
        have hp_eq : countFin (I.paused s) = f := by omega
        have hltB : countFin (I.paused s) < B := by have := I.hB; omega
        rcases exists_of_countFin_lt hltB with ⟨c_move, hm_idle⟩
        rcases I.soloMove s q0 c_move hm_idle (by omega) with
          ⟨s_next, hother, hneq, hnotroot, hnotpin, hnotres, hnotforb, hp2, hpin2, hpk2⟩
        -- Prove X (root s_next q0).1 = true by counting Out = slotIsRoot || slotPinned || slotReserved = R + f
        let Out : Fin M → Bool := fun x =>
          slotIsRoot (I.root s) x || slotPinned (I.pinned s) x || slotReserved (I.parked s) x
        have hX_disj_Out : ∀ x, ¬ (X x = true ∧ Out x = true) := by
          intro x ⟨hXx, hOx⟩
          rcases Bool.or_eq_true_iff.mp hOx with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · rcases List.any_eq_true.mp h1 with ⟨q, _, hq⟩
              have hqx := beq_iff_eq.mp hq
              by_cases hqq0 : q = q0
              · subst hqq0; rw [hqx, hXx] at hcur_out; simp at hcur_out
              · rw [ec.other_roots q hqq0] at hqx
                have hor := inv.X_disj_other_roots x hXx
                have hiso : slotIsOtherRoot (I.root s0) q0 x = true :=
                  List.any_eq_true.mpr ⟨q, mem_finRange_self q, by simp [hqq0, hqx]⟩
                rw [hiso] at hor; simp at hor
            · rcases List.any_eq_true.mp h2 with ⟨c, _, hc⟩
              have hpc := beq_iff_eq.mp hc
              by_cases hp1 : pad c = true
              · rw [ec.pad_pin_eq c hp1] at hpc
                have := inv.pad_disj_X c x hp1 hpc; rw [hXx] at this; simp at this
              · by_cases ht1 : temp c = true
                · rcases ec.temp_ok c ht1 with ⟨y, hy, hyX, _, _⟩
                  rw [hpc] at hy; cases hy; rw [hXx] at hyX; simp at hyX
                · have := ec.no_extra c (by cases h : pad c <;> simp_all) (by cases h : temp c <;> simp_all)
                  rw [this] at hpc; simp at hpc
          · rcases List.any_eq_true.mp h3 with ⟨c, _, hc⟩
            rw [ec.parked_eq] at hc
            cases hpk : I.parked s0 c with
            | none => rw [hpk] at hc; simp at hc
            | some p =>
              rw [hpk] at hc
              have hout := inv.parked_tgt_outside_X c p.1 p.2 hpk
              rw [beq_iff_eq.mp hc, hXx] at hout; simp at hout
        have hd_rp : ∀ x, ¬ (slotIsRoot (I.root s) x = true ∧ slotPinned (I.pinned s) x = true) := by
          intro x ⟨hr, hp⟩
          rcases List.any_eq_true.mp hp with ⟨c, _, hc⟩; have hpc := beq_iff_eq.mp hc
          by_cases hp1 : pad c = true
          · have := ec.pad_disj_roots c x hp1 hpc; rw [hr] at this; simp at this
          · by_cases ht1 : temp c = true
            · rcases ec.temp_ok c ht1 with ⟨y, hy, _, hnr, _⟩
              rw [hpc] at hy; cases hy; rw [hr] at hnr; simp at hnr
            · have := ec.no_extra c (by cases h : pad c <;> simp_all) (by cases h : temp c <;> simp_all)
              rw [this] at hpc; simp at hpc
        have hd_rpres : ∀ x, ¬ ((slotIsRoot (I.root s) x || slotPinned (I.pinned s) x) = true ∧
            slotReserved (I.parked s) x = true) := by
          intro x ⟨h12, hres⟩
          rcases List.any_eq_true.mp hres with ⟨c, _, hc⟩
          cases hpk : I.parked s c with
          | none => rw [hpk] at hc; simp at hc
          | some p =>
            rw [hpk] at hc; have hjx := beq_iff_eq.mp hc
            rcases Bool.or_eq_true_iff.mp h12 with hr | hp
            · have := ec.parked_tgt_disj_roots c p.1 p.2 hpk; rw [hjx, hr] at this; simp at this
            · rcases List.any_eq_true.mp hp with ⟨c', _, hc'⟩; have hpc' := beq_iff_eq.mp hc'
              by_cases hp1 : pad c' = true
              · rw [ec.pad_pin_eq c' hp1] at hpc'; rw [ec.parked_eq] at hpk
                have := inv.parked_tgt_disj_pad c p.1 p.2 hpk
                have hisp : slotPinned (I.pinned s0) p.2 = true :=
                  List.any_eq_true.mpr ⟨c', mem_finRange_self c', by rw [hpc', hjx]; simp⟩
                rw [hisp] at this; simp at this
              · by_cases ht1 : temp c' = true
                · rcases ec.temp_ok c' ht1 with ⟨y, hy, _, _, hnr⟩
                  rw [hpc'] at hy; cases hy; rw [hres] at hnr; simp at hnr
                · have := ec.no_extra c' (by cases h : pad c' <;> simp_all) (by cases h : temp c' <;> simp_all)
                  rw [this] at hpc'; simp at hpc'
        have hOut_cnt : countFin Out = R + f := by
          unfold Out
          rw [countFin_disjoint_union _ _ hd_rpres, countFin_disjoint_union _ _ hd_rp,
              countFin_roots _ (I.roots_distinct s), entryCut_pinned_count inv ec,
              ec.parked_eq, stageInv_reserved_count inv]
          omega
        have hj_not_Out : Out (I.root s_next q0).1 = false := by
          unfold Out; rw [hnotroot, hnotpin, hnotres]; rfl
        have hX_hit : X (I.root s_next q0).1 = true := by
          cases hXj : X (I.root s_next q0).1
          · exfalso
            let U := fun x => X x || Out x
            have hU : countFin U = M := by
              rw [countFin_disjoint_union _ _ hX_disj_Out, inv.X_size, hOut_cnt]; omega
            have hjU : U (I.root s_next q0).1 = false := by
              show (X (I.root s_next q0).1 || Out (I.root s_next q0).1) = false
              rw [hXj, hj_not_Out]; rfl
            have hle := countFin_insert_strict (I.root s_next q0).1 (P := U) (Q := fun _ => true)
              (fun _ _ => rfl) hjU rfl
            rw [countFin_true] at hle; omega
          · rfl
        -- Build EntryCut for s_next!
        refine ⟨s_next, temp, ?_, hX_hit⟩
        refine ⟨by rw [hpk2]; exact ec.temp_disj, ?_, by rw [hpin2]; exact ec.temp_inj,
                by rw [hpin2]; exact ec.temp_pad_disj, by rw [hpin2]; exact ec.no_extra,
                by rw [hp2, hpk2]; exact ec.paused_eq,
                fun q hq => (hother q hq).trans (ec.other_roots q hq),
                hpk2.trans ec.parked_eq, by rw [hpin2]; exact ec.pad_pin_eq, ?_, ?_, ?_⟩
        · intro c htc
          rcases ec.temp_ok c htc with ⟨x, hx, hxX, hnr, hres⟩
          refine ⟨x, by rw [hpin2, hx], hxX, ?_, by rw [hpk2, hres]⟩
          cases hr : slotIsRoot (I.root s_next) x
          · rfl
          · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
            have hqx := beq_iff_eq.mp hq
            by_cases hqq0 : q = q0
            · subst hqq0
              have hisp : slotPinned (I.pinned s) x = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hx⟩
              rw [hqx, hisp] at hnotpin; simp at hnotpin
            · rw [hother q hqq0] at hqx
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
              rw [hisr] at hnr; simp at hnr
        · intro c x hpc hx; rw [hpin2] at hx
          cases hr : slotIsRoot (I.root s_next) x
          · rfl
          · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
            have hqx := beq_iff_eq.mp hq
            by_cases hqq0 : q = q0
            · subst hqq0
              have hisp : slotPinned (I.pinned s) x = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hx⟩
              rw [hqx, hisp] at hnotpin; simp at hnotpin
            · rw [hother q hqq0] at hqx
              have hnr := ec.pad_disj_roots c x hpc hx
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
              rw [hisr] at hnr; simp at hnr
        · intro c h j hpk; rw [hpk2] at hpk
          cases hr : slotIsRoot (I.root s_next) j
          · rfl
          · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
            have hqj := beq_iff_eq.mp hq
            by_cases hqq0 : q = q0
            · subst hqq0
              have hisres : slotReserved (I.parked s) j = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange_self c, by simp [hpk]⟩
              rw [hqj, hisres] at hnotres; simp at hnotres
            · rw [hother q hqq0] at hqj
              have hnr := ec.parked_tgt_disj_roots c h j hpk
              have hisr : slotIsRoot (I.root s) j = true :=
                List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqj⟩
              rw [hisr] at hnr; simp at hnr
        · intro c h j hpk heq; rw [hpk2] at hpk
          have hne_old := ec.parked_exp_displaced c h j hpk
          have hforb : identityForbidden (I.parked s) (I.root s q0) (I.root s_next q0) = true :=
            List.any_eq_true.mpr ⟨c, mem_finRange_self c, by simp only [hpk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨heq, hne_old⟩⟩
          rw [hforb] at hnotforb; simp at hnotforb
      | succ rem' ih =>
        intro s temp hrem ec hcur_out
        -- Pin current outside slot (root s q0).1 with an idle temp reader c_read, then soloMove!
        have hp_cnt := entryCut_paused_count inv ec
        have hp_lt_f : countFin (I.paused s) < f := by omega
        have hp_lt_B : countFin (I.paused s) < B := by have := I.hB; omega
        rcases exists_of_countFin_lt hp_lt_B with ⟨c_read, hcr_idle⟩
        rcases I.pinReader s q0 c_read hcr_idle hp_lt_f with
          ⟨s1, hroot1, hpaused1, hpinned1, hparked1⟩
        let temp1 : Fin B → Bool := fun c => if c == c_read then true else temp c
        have hcr_not_pad : pad c_read = false := by
          have h0 := ec.paused_eq c_read; rw [hcr_idle] at h0
          cases h : pad c_read; rfl; simp [h] at h0
        have hcr_not_pk : isParkedOn (I.parked s) c_read = false := by
          have h0 := ec.paused_eq c_read; rw [hcr_idle] at h0
          cases h : isParkedOn (I.parked s) c_read; rfl; simp [h] at h0
        have hcr_not_tmp : temp c_read = false := by
          have h0 := ec.paused_eq c_read; rw [hcr_idle] at h0
          cases h : temp c_read; rfl; simp [h] at h0
        have ht1_cnt : countFin temp1 = countFin temp + 1 := by
          rw [countFin_update_true _ _ hcr_not_tmp]
        have hp1_cnt : countFin (I.paused s1) = countFin (I.paused s) + 1 := by
          have heq : I.paused s1 = fun c => if c == c_read then true else I.paused s c := funext hpaused1
          rw [heq, countFin_update_true _ _ hcr_idle]
        have hp1_lt_B : countFin (I.paused s1) < B := by have := I.hB; omega
        rcases exists_of_countFin_lt hp1_lt_B with ⟨c_move, hm_idle⟩
        rcases I.soloMove s1 q0 c_move hm_idle (by omega) with
          ⟨s2, hother, hneq, hnotroot, hnotpin, hnotres, hnotforb, hp2, hpin2, hpk2⟩
        -- Build EntryCut for s2 with temp1!
        have ec2 : EntryCut I q0 X pad k padCount i s0 s2 temp1 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq => by rw [hother q hq, hroot1, ec.other_roots q hq],
                  by rw [hpk2, hparked1, ec.parked_eq], ?_, ?_, ?_, ?_⟩
          · intro c ⟨htc, hor⟩; rw [hpk2, hparked1] at hor
            by_cases hcc : c = c_read
            · subst hcc; cases hor with
              | inl h => rw [hcr_not_pad] at h; simp at h
              | inr h => rw [hcr_not_pk] at h; simp at h
            · simp [temp1, hcc] at htc; exact ec.temp_disj c ⟨htc, hor⟩
          · intro c htc; rw [hpin2, hpinned1 c, hpk2, hparked1]
            by_cases hcc : c = c_read
            · subst hcc; simp only [beq_self_eq_true, ↓reduceIte]
              refine ⟨(I.root s q0).1, rfl, hcur_out, ?_, ?_⟩
              · cases hr : slotIsRoot (I.root s2) (I.root s q0).1
                · rfl
                · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
                  have hqx := beq_iff_eq.mp hq
                  by_cases hqq0 : q = q0
                  · subst hqq0; rw [hroot1] at hneq; exact hneq hqx
                  · rw [hother q hqq0, hroot1] at hqx
                    exact hqq0 (I.roots_distinct s q q0 hqx)
              · cases hr : slotReserved (I.parked s) (I.root s q0).1
                · rfl
                · exfalso; rcases List.any_eq_true.mp hr with ⟨c', _, hc'⟩
                  cases hpk' : I.parked s c' with
                  | none => rw [hpk'] at hc'; simp at hc'
                  | some p' =>
                    rw [hpk'] at hc'
                    have hnr := ec.parked_tgt_disj_roots c' p'.1 p'.2 hpk'
                    have hisr : slotIsRoot (I.root s) p'.2 = true :=
                      List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [beq_iff_eq.mp hc']; simp⟩
                    rw [hisr] at hnr; simp at hnr
            · simp only [temp1, beq_false_of_ne hcc, Bool.false_eq_true, ↓reduceIte] at htc ⊢
              rcases ec.temp_ok c htc with ⟨x, hx, hxX, hnr, hres⟩
              refine ⟨x, hx, hxX, ?_, hres⟩
              cases hr : slotIsRoot (I.root s2) x
              · rfl
              · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
                have hqx := beq_iff_eq.mp hq
                by_cases hqq0 : q = q0
                · subst hqq0
                  have hisp : slotPinned (I.pinned s1) x = true :=
                    List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hpinned1 c]; simp [beq_false_of_ne hcc, hx]⟩
                  rw [hqx, hisp] at hnotpin; simp at hnotpin
                · rw [hother q hqq0, hroot1] at hqx
                  have hisr : slotIsRoot (I.root s) x = true :=
                    List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
                  rw [hisr] at hnr; simp at hnr
          · intro c1 c2 x h1 h2 hx1 hx2
            rw [hpin2, hpinned1 c1] at hx1; rw [hpin2, hpinned1 c2] at hx2
            by_cases hc1 : c1 = c_read <;> by_cases hc2 : c2 = c_read
            · rw [hc1, hc2]
            · subst hc1; simp at hx1; simp [beq_false_of_ne hc2] at hx2
              simp [temp1, hc2] at h2
              rcases ec.temp_ok c2 h2 with ⟨y, hy, _, hnr, _⟩
              rw [hx2] at hy; cases hy
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [hx1]; simp⟩
              rw [hisr] at hnr; simp at hnr
            · subst hc2; simp at hx2; simp [beq_false_of_ne hc1] at hx1
              simp [temp1, hc1] at h1
              rcases ec.temp_ok c1 h1 with ⟨y, hy, _, hnr, _⟩
              rw [hx1] at hy; cases hy
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [hx2]; simp⟩
              rw [hisr] at hnr; simp at hnr
            · simp [beq_false_of_ne hc1] at hx1; simp [beq_false_of_ne hc2] at hx2
              simp [temp1, hc1] at h1; simp [temp1, hc2] at h2
              exact ec.temp_inj c1 c2 x h1 h2 hx1 hx2
          · intro c1 c2 x ht1 hp2' hx1 hx2
            rw [hpin2, hpinned1 c1] at hx1; rw [hpin2, hpinned1 c2] at hx2
            have hc2 : c2 ≠ c_read := fun heq => by rw [heq, hcr_not_pad] at hp2'; simp at hp2'
            simp [beq_false_of_ne hc2] at hx2
            by_cases hc1 : c1 = c_read
            · subst hc1; simp at hx1
              have hnr := ec.pad_disj_roots c2 x hp2' hx2
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [hx1]; simp⟩
              rw [hisr] at hnr; simp at hnr
            · simp [hc1] at hx1; simp [temp1, hc1] at ht1
              exact ec.temp_pad_disj c1 c2 x ht1 hp2' hx1 hx2
          · intro c hnp hnt; rw [hpin2, hpinned1 c]
            by_cases hcc : c = c_read
            · subst hcc; simp [temp1] at hnt
            · simp [temp1, hcc] at hnt ⊢; exact ec.no_extra c hnp hnt
          · intro c; rw [hp2, hpaused1 c, hpk2, hparked1]
            by_cases hcc : c = c_read
            · subst hcc; simp [temp1]
            · simp [temp1, hcc, ec.paused_eq c]
          · intro c hpc; rw [hpin2, hpinned1 c]
            have hne : c ≠ c_read := fun heq => by rw [heq, hcr_not_pad] at hpc; simp at hpc
            simp [beq_false_of_ne hne, ec.pad_pin_eq c hpc]
          · intro c x hpc hx; rw [hpin2, hpinned1 c] at hx
            have hne : c ≠ c_read := fun heq => by rw [heq, hcr_not_pad] at hpc; simp at hpc
            simp [beq_false_of_ne hne] at hx
            cases hr : slotIsRoot (I.root s2) x
            · rfl
            · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
              have hqx := beq_iff_eq.mp hq
              by_cases hqq0 : q = q0
              · subst hqq0
                have hisp : slotPinned (I.pinned s1) x = true :=
                  List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hpinned1 c]; simp [beq_false_of_ne hne, hx]⟩
                rw [hqx, hisp] at hnotpin; simp at hnotpin
              · rw [hother q hqq0, hroot1] at hqx
                have hnr := ec.pad_disj_roots c x hpc hx
                have hisr : slotIsRoot (I.root s) x = true :=
                  List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
                rw [hisr] at hnr; simp at hnr
          · intro c h j hpk; rw [hpk2, hparked1] at hpk
            cases hr : slotIsRoot (I.root s2) j
            · rfl
            · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩
              have hqj := beq_iff_eq.mp hq
              by_cases hqq0 : q = q0
              · subst hqq0
                have hisres : slotReserved (I.parked s1) j = true :=
                  List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hparked1]; simp [hpk]⟩
                rw [hqj, hisres] at hnotres; simp at hnotres
              · rw [hother q hqq0, hroot1] at hqj
                have hnr := ec.parked_tgt_disj_roots c h j hpk
                have hisr : slotIsRoot (I.root s) j = true :=
                  List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqj⟩
                rw [hisr] at hnr; simp at hnr
          · intro c h j hpk heq; rw [hpk2, hparked1] at hpk
            have hne_old := ec.parked_exp_displaced c h j hpk
            have hforb : identityForbidden (I.parked s1) (I.root s1 q0) (I.root s2 q0) = true :=
              List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hparked1, hroot1]; simp only [hpk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨heq, hne_old⟩⟩
            rw [hforb] at hnotforb; simp at hnotforb
        by_cases hin2 : X (I.root s2 q0).1 = true
        · exact ⟨s2, temp1, ec2, hin2⟩
        · exact ih s2 temp1 (by omega) ec2 (by cases h : X (I.root s2 q0).1 <;> simp_all)
    -- Start hloop from s0 with temp = false
    have ec0 : EntryCut I q0 X pad k padCount i s0 s0 (fun _ => false) :=
      ⟨fun _ ⟨h, _⟩ => by simp at h, fun _ h => by simp at h,
       fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h,
       fun c hnp _ => inv.no_extra_readers c hnp,
       fun c => by rw [inv.paused_eq c, Bool.or_false],
       fun _ _ => rfl, rfl, fun _ _ => rfl,
       inv.pad_disj_roots, inv.parked_tgt_disj_roots, inv.parked_exp_displaced⟩
    rcases hloop n s0 (fun _ => false) (by rw [countFin_false]; omega) ec0 hout0 with
      ⟨s_end, temp_end, ec_end, hin_end⟩
    -- Release all temporary readers to restore StageInv!
    rcases release_temp_readers I pad (countFin temp_end) s_end temp_end rfl
      (fun c hc => by rcases ec_end.temp_ok c hc with ⟨x, hx, _⟩; exact ⟨x, hx⟩)
      ec_end.no_extra ec_end.temp_disj ec_end.paused_eq with
      ⟨s', hr', hpk', hpad_pin', hno_pin', hpau'⟩
    refine ⟨s', ?_, by rw [hr']; exact hin_end⟩
    refine ⟨inv.X_size, ?_, inv.pad_size, ?_, ?_, ?_, ?_, inv.pad_nondesignated, hno_pin',
            by rw [hpk', ec_end.parked_eq]; exact inv.parked_count,
            by rw [hpk']; exact hpau',
            by rw [hpk', ec_end.parked_eq]; exact inv.parked_exp_in_X,
            by rw [hpk', hr']; exact ec_end.parked_exp_displaced,
            by rw [hpk', ec_end.parked_eq]; exact inv.parked_exp_distinct,
            by rw [hpk', ec_end.parked_eq]; exact inv.parked_tgt_outside_X,
            by rw [hpk', hr']; exact ec_end.parked_tgt_disj_roots, ?_,
            by rw [hpk', ec_end.parked_eq]; exact inv.parked_tgt_distinct⟩
    · intro x hXx
      have hsame : slotIsOtherRoot (I.root s') q0 x = slotIsOtherRoot (I.root s0) q0 x := by
        unfold slotIsOtherRoot; rw [hr']
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor <;> rintro ⟨q, hq, hne, hqx⟩
        · have hne' : q ≠ q0 := fun heq => by subst heq; simp at hne
          rw [ec_end.other_roots q hne'] at hqx; exact ⟨q, hq, hne, hqx⟩
        · have hne' : q ≠ q0 := fun heq => by subst heq; simp at hne
          rw [← ec_end.other_roots q hne'] at hqx; exact ⟨q, hq, hne, hqx⟩
      rw [hsame]; exact inv.X_disj_other_roots x hXx
    · intro c hc; rw [hpad_pin' c hc, ec_end.pad_pin_eq c hc]; exact inv.pad_all_pinned c hc
    · intro c x hc hx; rw [hpad_pin' c hc, ec_end.pad_pin_eq c hc] at hx; exact inv.pad_disj_X c x hc hx
    · intro c x hc hx; rw [hpad_pin' c hc] at hx; rw [hr']; exact ec_end.pad_disj_roots c x hc hx
    · intro c1 c2 x h1 h2 hx1 hx2
      rw [hpad_pin' c1 h1, ec_end.pad_pin_eq c1 h1] at hx1
      rw [hpad_pin' c2 h2, ec_end.pad_pin_eq c2 h2] at hx2
      exact inv.pad_inj c1 c2 x h1 h2 hx1 hx2
    · intro c h j hpk; rw [hpk', ec_end.parked_eq] at hpk
      cases hp : slotPinned (I.pinned s') j
      · rfl
      · exfalso; rcases List.any_eq_true.mp hp with ⟨c', _, hc'⟩
        have hpc' := beq_iff_eq.mp hc'
        by_cases hpc1 : pad c' = true
        · rw [hpad_pin' c' hpc1, ec_end.pad_pin_eq c' hpc1] at hpc'
          have hnr := inv.parked_tgt_disj_pad c h j hpk
          have hisp : slotPinned (I.pinned s0) j = true :=
            List.any_eq_true.mpr ⟨c', mem_finRange_self c', beq_iff_eq.mpr hpc'⟩
          rw [hisp] at hnr; simp at hnr
        · have := hno_pin' c' (by cases h : pad c' <;> simp_all)
          rw [this] at hpc'; simp at hpc'

/--
  At `i = k * T`, `force_entry` yields `False`!
  Because `root s0 q0` cannot be in `X` with a non-forbidden identity when all `k * T`
  identities in `X` are already expected by parked writers, `force_entry` forces `soloMove`
  to land in `X`, contradicting `identityForbidden = false`!
-/
theorem stage_K_contradiction {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount : Nat) (hM : M = R + f + k) (hbK : padCount + k * T ≤ f)
    (s0 : I.State) (inv : StageInv I q0 X pad k padCount (k * T) s0) : False := by
  -- First show root s0 q0 cannot be in X: if it were, parked_exp_displaced says none of the k*T
  -- parked writers expect root s0 q0, so at most k*T - 1 identities in X are expected, contradiction!
  -- Actually force_entry directly gives s' with StageInv ... (k*T) s' and X (root s' q0).1 = true!
  rcases force_entry I q0 X pad k padCount (k * T) hM hbK s0 inv with ⟨s', inv', hin'⟩
  -- In s', root s' q0 = (j, b) with X j = true, and NO parked writer expects (j, b) (by parked_exp_displaced)!
  -- Same counting contradiction as all_X_identities_forbidden!
  let j := (I.root s' q0).1
  let b := (I.root s' q0).2
  have hno_c : ∀ c tgt, I.parked s' c ≠ some ((j, b), tgt) := by
    intro c tgt hpc
    exact inv'.parked_exp_displaced c (j, b) tgt hpc rfl
  let isExp : Fin M → Fin T → Bool := fun x t =>
    (List.finRange B).any (fun c =>
      match I.parked s' c with | some (h, _) => h == (x, t) | none => false)
  have hsum_le : ∀ (l : List (Fin M)) (init : Nat), l.Nodup →
      l.foldl (fun acc x => acc + countFin (isExp x)) init ≤
        init + l.countP X * T - (if j ∈ l then 1 else 0) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons a tail ih =>
      intro init hnd'
      have hnd2 := List.nodup_cons.mp hnd'
      have step := ih (init + countFin (isExp a)) hnd2.2
      simp only [List.foldl_cons, List.countP_cons]
      by_cases haj : a = j
      · subst a
        have hnotmem : j ∉ tail := hnd2.1
        have hmem : j ∈ j :: tail := List.mem_cons_self _ _
        simp only [hin', ↓reduceIte, hmem, hnotmem] at step ⊢
        have hisExp_false : isExp j b = false := by
          unfold isExp
          cases h : (List.finRange B).any (fun c =>
            match I.parked s' c with | some (h, _) => h == (j, b) | none => false)
          · rfl
          · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
            cases hpc : I.parked s' c with
            | none => rw [hpc] at hc; simp at hc
            | some p =>
              rw [hpc] at hc; simp at hc
              exact hno_c c p.2 (by rw [hpc]; exact congrArg some (Prod.ext hc rfl))
        have hltT : countFin (isExp j) + 1 ≤ T := by
          have h1 := countFin_insert_strict b (P := isExp j) (Q := fun _ => true)
            (fun _ _ => rfl) hisExp_false rfl
          rw [countFin_true] at h1; exact h1
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hmem_iff : (j ∈ a :: tail) ↔ (j ∈ tail) := by simp [List.mem_cons, Ne.symm haj]
        cases hXa : X a
        · have hzero : countFin (isExp a) = 0 := by
            unfold countFin
            have hz : ∀ (lt : List (Fin T)), lt.countP (isExp a) = 0 := by
              intro lt; induction lt with
              | nil => rfl
              | cons t0 ts iht =>
                have hf : isExp a t0 = false := by
                  unfold isExp
                  cases h : (List.finRange B).any (fun c =>
                    match I.parked s' c with | some (h, _) => h == (a, t0) | none => false)
                  · rfl
                  · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
                    cases hpc : I.parked s' c with
                    | none => rw [hpc] at hc; simp at hc
                    | some p =>
                      rw [hpc] at hc; simp at hc
                      have hXin := inv'.parked_exp_in_X c p.1 p.2 hpc
                      have hpa : p.1.1 = a := congrArg Prod.fst hc
                      rw [hpa, hXa] at hXin; simp at hXin
                simp [List.countP_cons, hf, iht]
            exact hz _
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [hzero, Nat.add_zero] at step ⊢
          by_cases hjt : j ∈ tail <;> simp [hmem_iff, hjt] at step ⊢ <;> omega
        · have hleT : countFin (isExp a) ≤ T := countFin_le T (isExp a)
          simp only [↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]
          by_cases hjt : j ∈ tail <;> simp [hmem_iff, hjt] at step ⊢ <;> omega
  let countClientHits : List (Fin B) → Nat := fun lc =>
    (List.finRange M).foldl (fun acc x =>
      acc + countFin (fun t => lc.any (fun c =>
        match I.parked s' c with | some (h, _) => h == (x, t) | none => false))) 0
  have hshift : ∀ (l : List (Fin M)) (g : Fin M → Nat) (a : Nat),
      l.foldl (fun acc y => acc + g y) (a + 1) = l.foldl (fun acc y => acc + g y) a + 1 := by
    intro l g; induction l with
    | nil => intro a; rfl
    | cons y ys ihy =>
      intro a; simp only [List.foldl_cons]
      have : a + 1 + g y = (a + g y) + 1 := by omega
      rw [this, ihy]
  have hclient : ∀ (lc : List (Fin B)), lc.Nodup →
      lc.countP (isParkedOn (I.parked s')) ≤ countClientHits lc := by
    intro lc hnd; induction lc with
    | nil => simp [countClientHits]
    | cons c tail ih =>
      have hnd' := List.nodup_cons.mp hnd; have ih' := ih hnd'.2
      cases hpc : I.parked s' c with
      | none =>
        have hf : isParkedOn (I.parked s') c = false := by simp [isParkedOn, hpc]
        simp only [List.countP_cons, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat), i1 ≤ i2 →
            lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
              match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
            lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
              match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i2 := by
          intro lm; induction lm with
          | nil => intro i1 i2 h12; exact h12
          | cons x xs ihx =>
            intro i1 i2 h12; simp only [List.foldl_cons]; apply ihx
            have hm : countFin (fun t => tail.any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false)) ≤
              countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false)) :=
              countFin_mono (fun t ht => by simp [List.any_cons, ht])
            omega
        have := hfold (List.finRange M) 0 0 (Nat.le_refl 0)
        unfold countClientHits at *; omega
      | some p =>
        rcases p with ⟨⟨x0, t0⟩, j0⟩
        have ht : isParkedOn (I.parked s') c = true := by simp [isParkedOn, hpc]
        simp only [List.countP_cons, ht, ↓reduceIte]
        have hnew : tail.any (fun c' =>
            match I.parked s' c' with | some (h, _) => h == (x0, t0) | none => false) = false := by
          cases h : tail.any (fun c' =>
            match I.parked s' c' with | some (h, _) => h == (x0, t0) | none => false)
          · rfl
          · exfalso; rcases List.any_eq_true.mp h with ⟨c', hc't, hc'eq⟩
            cases hpc' : I.parked s' c' with
            | none => rw [hpc'] at hc'eq; simp at hc'eq
            | some p' =>
              rw [hpc'] at hc'eq; simp at hc'eq
              exact hnd'.1 (inv'.parked_exp_distinct c' c p'.1 (x0, t0) p'.2 j0 hpc' hpc hc'eq ▸ hc't)
        have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat),
            (x0 ∈ lm → lm.Nodup → i1 ≤ i2 →
              lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i1 + 1 ≤
              lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i2) ∧
            (i1 ≤ i2 →
              lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
              lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false))) i2) := by
          intro lm; induction lm with
          | nil => intro i1 i2; exact ⟨fun h => by simp at h, fun h => h⟩
          | cons x xs ihx =>
            intro i1 i2
            have hm : countFin (fun t => tail.any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false)) ≤
              countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s' c' with | some (h, _) => h == (x, t) | none => false)) :=
              countFin_mono (fun t ht => by simp [List.any_cons, ht])
            constructor
            · intro hmem hndm h12
              have hndm' := List.nodup_cons.mp hndm
              simp only [List.foldl_cons]
              cases List.mem_cons.mp hmem with
              | inl hxx0 =>
                subst x
                have hstrict : countFin (fun t => tail.any (fun c' =>
                    match I.parked s' c' with | some (h, _) => h == (x0, t) | none => false)) + 1 ≤
                  countFin (fun t => (c :: tail).any (fun c' =>
                    match I.parked s' c' with | some (h, _) => h == (x0, t) | none => false)) :=
                  countFin_insert_strict t0 (fun t ht => by simp [List.any_cons, ht]) hnew (by simp only [List.any_cons, hpc, Bool.or_eq_true, beq_iff_eq]; left; trivial)
                have hmon2 := (ihx (i1 + countFin (fun t => tail.any (fun c' =>
                    match I.parked s' c' with | some (h, _) => h == (x0, t) | none => false)) + 1)
                  (i2 + countFin (fun t => (c :: tail).any (fun c' =>
                    match I.parked s' c' with | some (h, _) => h == (x0, t) | none => false)))).2 (by omega)
                rw [hshift] at hmon2; exact hmon2
              | inr hxsm => exact (ihx _ _).1 hxsm hndm'.2 (by omega)
            · intro h12; simp only [List.foldl_cons]; exact (ihx _ _).2 (by omega)
        have hstep := (hfold (List.finRange M) 0 0).1 (mem_finRange_self x0) (nodup_finRange_self M) (Nat.le_refl 0)
        unfold countClientHits at *; omega
  have hsum_ge := hclient (List.finRange B) (nodup_finRange_self B)
  have hle := hsum_le (List.finRange M) 0 (nodup_finRange_self M)
  have hmemj : j ∈ List.finRange M := mem_finRange_self j
  simp only [hmemj, ↓reduceIte, Nat.zero_add] at hle
  have hXcnt : (List.finRange M).countP X = k := inv'.X_size
  rw [hXcnt] at hle
  have hpcnt : countFin (isParkedOn (I.parked s')) = k * T := inv'.parked_count
  have hkpos : 1 ≤ k := by
    have h1 := countFin_insert_strict j (P := fun _ => false) (Q := X) (fun _ h => by simp at h) rfl hin'
    rw [countFin_false] at h1; rw [inv'.X_size] at h1; omega
  have hpos : 1 ≤ k * T := Nat.mul_pos hkpos I.hT
  change countFin (isParkedOn (I.parked s')) ≤ (List.finRange M).foldl (fun acc x => acc + countFin (isExp x)) 0 at hsum_ge
  omega

/--
  **Force Exit Target Lemma (§3.2):**
  From `StageInv I q0 X pad k padCount i s0` with `i < k * T`, `padCount + k * T <= f`,
  `i < d`, and `X (root s0 q0).1 = true`, advances to `StageInv I q0 X pad k padCount (i + 1) s'`.
-/
theorem force_exit_target {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount i : Nat) (_hM : M = R + f + k)
    (hbK : padCount + k * T ≤ f) (hiK : i < k * T) (hid : i < d)
    (s0 : I.State) (inv : StageInv I q0 X pad k padCount i s0)
    (hin0 : X (I.root s0 q0).1 = true) :
    ∃ s' : I.State, StageInv I q0 X pad k padCount (i + 1) s' := by
  -- Reserve one idle designated client c_probe (< d, not parked, not pad since pad >= d)!
  have hpk_lt_d : countFin (fun c : Fin B => decide (c.val < d) && isParkedOn (I.parked s0) c) < d := by
    have hle : countFin (fun c : Fin B => decide (c.val < d) && isParkedOn (I.parked s0) c) ≤
        countFin (isParkedOn (I.parked s0)) :=
      countFin_mono (fun c hc => (Bool.and_eq_true_iff.mp hc).2)
    rw [inv.parked_count] at hle; omega
  -- Since d <= B, there is a Fin B with c.val < d and isParkedOn = false!
  have hex_probe : ∃ c_probe : Fin B, c_probe.val < d ∧ I.paused s0 c_probe = false := by
    have hcnt_d : countFin (fun c : Fin B => decide (c.val < d)) = d := by
      have hinj : ∀ (a b : Fin d), (⟨a.val, Nat.lt_of_lt_of_le a.isLt I.hd⟩ : Fin B) =
          ⟨b.val, Nat.lt_of_lt_of_le b.isLt I.hd⟩ → a = b := by
        intro a b h; exact Fin.ext (Fin.mk.inj h)
      have h1 := countFin_image_inj (fun a : Fin d => (⟨a.val, Nat.lt_of_lt_of_le a.isLt I.hd⟩ : Fin B)) hinj
      have heq : (fun c : Fin B => decide (c.val < d)) =
          (fun c : Fin B => (List.finRange d).any (fun a => (⟨a.val, Nat.lt_of_lt_of_le a.isLt I.hd⟩ : Fin B) == c)) := by
        funext c; apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
        constructor
        · intro hlt; exact ⟨⟨c.val, hlt⟩, mem_finRange_self _, Fin.ext rfl⟩
        · rintro ⟨a, _, ha⟩; have : a.val = c.val := congrArg Fin.val ha; omega
      rw [heq]; exact h1
    -- Count of c with c.val < d and isParkedOn = false is d - i > 0!
    have hsplit : countFin (fun c : Fin B => decide (c.val < d)) =
        countFin (fun c : Fin B => decide (c.val < d) && isParkedOn (I.parked s0) c) +
        countFin (fun c : Fin B => decide (c.val < d) && !isParkedOn (I.parked s0) c) := by
      have heq : (fun c : Fin B => decide (c.val < d)) =
          (fun c : Fin B => (decide (c.val < d) && isParkedOn (I.parked s0) c) ||
            (decide (c.val < d) && !isParkedOn (I.parked s0) c)) := by
        funext c; cases decide (c.val < d) <;> cases isParkedOn (I.parked s0) c <;> rfl
      rw [heq]
      exact countFin_disjoint_union _ _ (fun c ⟨h1, h2⟩ => by
        cases isParkedOn (I.parked s0) c <;> simp_all)
    have hpos : 0 < countFin (fun c : Fin B => decide (c.val < d) && !isParkedOn (I.parked s0) c) := by omega
    rcases exists_of_countFin_pos hpos with ⟨c_probe, hcp⟩
    rcases Bool.and_eq_true_iff.mp hcp with ⟨hlt, hnpk⟩
    have hlt' : c_probe.val < d := of_decide_eq_true hlt
    have hnpad : pad c_probe = false := by
      cases h : pad c_probe
      · rfl
      · exfalso; have := inv.pad_nondesignated c_probe h; omega
    have hnpk' : isParkedOn (I.parked s0) c_probe = false := by
      cases h : isParkedOn (I.parked s0) c_probe <;> simp_all
    exact ⟨c_probe, hlt', by rw [inv.paused_eq c_probe, hnpad, hnpk']; rfl⟩
  rcases hex_probe with ⟨c_probe, hc_des, hc_idle⟩
  -- A slot is usable when at least one of its identities is still available.
  -- The parked set stays fixed until the next outside target is found.
  -- Thus the number of usable slots is at most k * T - i.
  let usable : Fin M → Bool := fun x =>
    X x && (List.finRange T).any (fun b =>
      !(List.finRange B).any (fun c =>
        match I.parked s0 c with | some (h, _) => h == (x, b) | none => false))
  -- Prove countFin usable <= k * T - i (since each parked writer expects a distinct (x, b) in X,
  -- and each usable x has >= 1 unexpected (x, b), so (#expected) + (#usable) <= k * T)!
  have husable_le : countFin usable + i ≤ k * T := by
    let isExp : Fin M → Fin T → Bool := fun x t =>
      (List.finRange B).any (fun c =>
        match I.parked s0 c with | some (h, _) => h == (x, t) | none => false)
    -- For each x with X x = true: countFin (isExp x) + (if usable x then 1 else 0) <= T!
    have hper_x : ∀ x : Fin M,
        countFin (isExp x) + (if usable x then 1 else 0) ≤ (if X x then T else 0) := by
      intro x
      cases hXx : X x
      · have huf : usable x = false := by simp [usable, hXx]
        have hz : countFin (isExp x) = 0 := by
          unfold countFin
          have h0 : ∀ (lt : List (Fin T)), lt.countP (isExp x) = 0 := by
            intro lt; induction lt with
            | nil => rfl
            | cons t0 ts iht =>
              have hf : isExp x t0 = false := by
                unfold isExp
                cases h : (List.finRange B).any (fun c =>
                  match I.parked s0 c with | some (h, _) => h == (x, t0) | none => false)
                · rfl
                · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
                  cases hpc : I.parked s0 c with
                  | none => rw [hpc] at hc; simp at hc
                  | some p =>
                    rw [hpc] at hc; simp at hc
                    have := inv.parked_exp_in_X c p.1 p.2 hpc
                    rw [congrArg Prod.fst hc, hXx] at this; simp at this
              simp [List.countP_cons, hf, iht]
          exact h0 _
        simp [huf, hz]
      · simp only [↓reduceIte]
        cases hux : usable x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact countFin_le T (isExp x)
        · simp only [↓reduceIte]
          have hux' := hux
          simp only [usable, hXx, Bool.true_and, List.any_eq_true, Bool.not_eq_true'] at hux'
          rcases hux' with ⟨b0, _, hb0⟩
          have h1 := countFin_insert_strict b0 (P := isExp x) (Q := fun _ => true)
            (fun _ _ => rfl) hb0 rfl
          rw [countFin_true] at h1; exact h1
    -- Sum hper_x over all x in Fin M:
    have hsum : ∀ (l : List (Fin M)) (init : Nat),
        l.foldl (fun acc x => acc + countFin (isExp x)) init + l.countP usable ≤
          init + l.countP X * T := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a tail ih =>
        intro init
        have step := ih (init + countFin (isExp a))
        have hpa := hper_x a
        simp only [List.foldl_cons, List.countP_cons]
        cases hXa : X a <;> cases hua : usable a
        · simp [hXa, hua] at hpa ⊢; omega
        · simp [hXa, hua] at hpa
        · simp [hXa, hua] at hpa ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
        · simp [hXa, hua] at hpa ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
    -- And i <= sum over x of countFin (isExp x) (same injection as before)
    let countClientHits : List (Fin B) → Nat := fun lc =>
      (List.finRange M).foldl (fun acc x =>
        acc + countFin (fun t => lc.any (fun c =>
          match I.parked s0 c with | some (h, _) => h == (x, t) | none => false))) 0
    have hshift : ∀ (l : List (Fin M)) (g : Fin M → Nat) (a : Nat),
        l.foldl (fun acc y => acc + g y) (a + 1) = l.foldl (fun acc y => acc + g y) a + 1 := by
      intro l g; induction l with
      | nil => intro a; rfl
      | cons y ys ihy =>
        intro a; simp only [List.foldl_cons]
        have : a + 1 + g y = (a + g y) + 1 := by omega
        rw [this, ihy]
    have hclient : ∀ (lc : List (Fin B)), lc.Nodup →
        lc.countP (isParkedOn (I.parked s0)) ≤ countClientHits lc := by
      intro lc hnd; induction lc with
      | nil => simp [countClientHits]
      | cons c tail ih =>
        have hnd' := List.nodup_cons.mp hnd; have ih' := ih hnd'.2
        cases hpc : I.parked s0 c with
        | none =>
          have hf : isParkedOn (I.parked s0) c = false := by simp [isParkedOn, hpc]
          simp only [List.countP_cons, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat), i1 ≤ i2 →
              lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
              lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i2 := by
            intro lm; induction lm with
            | nil => intro i1 i2 h12; exact h12
            | cons x xs ihx =>
              intro i1 i2 h12; simp only [List.foldl_cons]; apply ihx
              have hm : countFin (fun t => tail.any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false)) ≤
                countFin (fun t => (c :: tail).any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false)) :=
                countFin_mono (fun t ht => by simp [List.any_cons, ht])
              omega
          have := hfold (List.finRange M) 0 0 (Nat.le_refl 0)
          unfold countClientHits at *; omega
        | some p =>
          rcases p with ⟨⟨x0, t0⟩, j0⟩
          have ht : isParkedOn (I.parked s0) c = true := by simp [isParkedOn, hpc]
          simp only [List.countP_cons, ht, ↓reduceIte]
          have hnew : tail.any (fun c' =>
              match I.parked s0 c' with | some (h, _) => h == (x0, t0) | none => false) = false := by
            cases h : tail.any (fun c' =>
              match I.parked s0 c' with | some (h, _) => h == (x0, t0) | none => false)
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c', hc't, hc'eq⟩
              cases hpc' : I.parked s0 c' with
              | none => rw [hpc'] at hc'eq; simp at hc'eq
              | some p' =>
                rw [hpc'] at hc'eq; simp at hc'eq
                exact hnd'.1 (inv.parked_exp_distinct c' c p'.1 (x0, t0) p'.2 j0 hpc' hpc hc'eq ▸ hc't)
          have hfold : ∀ (lm : List (Fin M)) (i1 i2 : Nat),
              (x0 ∈ lm → lm.Nodup → i1 ≤ i2 →
                lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i1 + 1 ≤
                lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i2) ∧
              (i1 ≤ i2 →
                lm.foldl (fun acc x => acc + countFin (fun t => tail.any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i1 ≤
                lm.foldl (fun acc x => acc + countFin (fun t => (c :: tail).any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false))) i2) := by
            intro lm; induction lm with
            | nil => intro i1 i2; exact ⟨fun h => by simp at h, fun h => h⟩
            | cons x xs ihx =>
              intro i1 i2
              have hm : countFin (fun t => tail.any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false)) ≤
                countFin (fun t => (c :: tail).any (fun c' =>
                  match I.parked s0 c' with | some (h, _) => h == (x, t) | none => false)) :=
                countFin_mono (fun t ht => by simp [List.any_cons, ht])
              constructor
              · intro hmem hndm h12
                have hndm' := List.nodup_cons.mp hndm
                simp only [List.foldl_cons]
                cases List.mem_cons.mp hmem with
                | inl hxx0 =>
                  subst x
                  have hstrict : countFin (fun t => tail.any (fun c' =>
                      match I.parked s0 c' with | some (h, _) => h == (x0, t) | none => false)) + 1 ≤
                    countFin (fun t => (c :: tail).any (fun c' =>
                      match I.parked s0 c' with | some (h, _) => h == (x0, t) | none => false)) :=
                    countFin_insert_strict t0 (fun t ht => by simp [List.any_cons, ht]) hnew (by simp only [List.any_cons, hpc, Bool.or_eq_true, beq_iff_eq]; left; trivial)
                  have hmon2 := (ihx (i1 + countFin (fun t => tail.any (fun c' =>
                      match I.parked s0 c' with | some (h, _) => h == (x0, t) | none => false)) + 1)
                    (i2 + countFin (fun t => (c :: tail).any (fun c' =>
                      match I.parked s0 c' with | some (h, _) => h == (x0, t) | none => false)))).2 (by omega)
                  rw [hshift] at hmon2; exact hmon2
                | inr hxsm => exact (ihx _ _).1 hxsm hndm'.2 (by omega)
              · intro h12; simp only [List.foldl_cons]; exact (ihx _ _).2 (by omega)
          have hstep := (hfold (List.finRange M) 0 0).1 (mem_finRange_self x0) (nodup_finRange_self M) (Nat.le_refl 0)
          unfold countClientHits at *; omega
    have hge := hclient (List.finRange B) (nodup_finRange_self B)
    have hle := hsum (List.finRange M) 0
    have hXcnt : (List.finRange M).countP X = k := inv.X_size
    rw [hXcnt, Nat.zero_add] at hle
    have hpcnt : countFin (isParkedOn (I.parked s0)) = i := inv.parked_count
    change countFin (isParkedOn (I.parked s0)) ≤ (List.finRange M).foldl (fun acc x => acc + countFin (isExp x)) 0 at hge
    rw [hpcnt] at hge
    have hu_eq : (List.finRange M).countP usable = countFin usable := rfl
    rw [hu_eq] at hle; omega
  -- Induct on the number of unpinned usable slots other than the current root.
  -- Pin the current slot before each probe except the last. An inside commit
  -- decreases rem. At rem = 0 the current slot cannot be reused, so the probe
  -- must select an outside target. Park it, release the pins and displace q0.
  have hprobe_loop : ∀ (rem : Nat) (s : I.State) (temp : Fin B → Bool),
      rem + countFin temp + 1 = countFin usable →
      temp c_probe = false →
      (∀ c, ¬ (temp c = true ∧ (pad c = true ∨ isParkedOn (I.parked s) c = true))) →
      (∀ c, temp c = true → ∃ x, I.pinned s c = some x ∧ usable x = true ∧
        slotIsRoot (I.root s) x = false) →
      (∀ c1 c2 x, temp c1 = true → temp c2 = true →
        I.pinned s c1 = some x → I.pinned s c2 = some x → c1 = c2) →
      (∀ c, pad c = false → temp c = false → I.pinned s c = none) →
      (∀ c, I.paused s c = (pad c || isParkedOn (I.parked s) c || temp c)) →
      (∀ q, q ≠ q0 → I.root s q = I.root s0 q) →
      I.parked s = I.parked s0 →
      (∀ c, pad c = true → I.pinned s c = I.pinned s0 c) →
      (∀ c x, pad c = true → I.pinned s c = some x → slotIsRoot (I.root s) x = false) →
      (∀ c h j, I.parked s c = some (h, j) → slotIsRoot (I.root s) j = false) →
      (∀ c h j, I.parked s c = some (h, j) → h ≠ I.root s q0) →
      usable (I.root s q0).1 = true →
      ∃ s' : I.State, StageInv I q0 X pad k padCount (i + 1) s' := by
    -- Helper to finish once we have `s_park` (with `c_probe` parked on `(root s q0, j_out)` with `X j_out = false`)
    -- and temporary readers `temp_cur`: release `temp_cur`, then `soloMove` to displace `root s q0`!
    have hfinish : ∀ (s_cur s_park : I.State) (temp_cur : Fin B → Bool) (j_out : Fin M),
        X j_out = false →
        slotIsRoot (I.root s_cur) j_out = false →
        slotPinned (I.pinned s_cur) j_out = false →
        slotReserved (I.parked s_cur) j_out = false →
        X (I.root s_cur q0).1 = true →
        temp_cur c_probe = false →
        (∀ c, ¬ (temp_cur c = true ∧ (pad c = true ∨ isParkedOn (I.parked s_cur) c = true))) →
        (∀ c, temp_cur c = true → ∃ x, I.pinned s_cur c = some x) →
        (∀ c, pad c = false → temp_cur c = false → I.pinned s_cur c = none) →
        (∀ c, I.paused s_cur c = (pad c || isParkedOn (I.parked s_cur) c || temp_cur c)) →
        (∀ q, q ≠ q0 → I.root s_cur q = I.root s0 q) →
        I.parked s_cur = I.parked s0 →
        (∀ c, pad c = true → I.pinned s_cur c = I.pinned s0 c) →
        (∀ c x, pad c = true → I.pinned s_cur c = some x → slotIsRoot (I.root s_cur) x = false) →
        (∀ c h j, I.parked s_cur c = some (h, j) → slotIsRoot (I.root s_cur) j = false) →
        (∀ c h j, I.parked s_cur c = some (h, j) → h ≠ I.root s_cur q0) →
        I.root s_park = I.root s_cur →
        (∀ c', I.paused s_park c' = if c' == c_probe then true else I.paused s_cur c') →
        I.pinned s_park = I.pinned s_cur →
        (∀ c', I.parked s_park c' = if c' == c_probe then some (I.root s_cur q0, j_out) else I.parked s_cur c') →
        ∃ s' : I.State, StageInv I q0 X pad k padCount (i + 1) s' := by
      intro s_cur s_park temp_cur j_out hj_out hnr_j hnp_j hnres_j hcurX hcp_nt
            hdisj_t hsome_t hnoex_t hpau_c hother_c hpk_c hpad_pin_c hpad_nr_c hpk_nr_c hpk_disp_c
            hr_pk hpau_pk hpin_pk hpk_pk
      have hcp_npad : pad c_probe = false := by
        cases h : pad c_probe; rfl; exfalso; have := inv.pad_nondesignated c_probe h; omega
      have hcp_npk : isParkedOn (I.parked s_cur) c_probe = false := by
        rw [hpk_c]; have h0 := inv.paused_eq c_probe; rw [hc_idle] at h0
        cases h : isParkedOn (I.parked s0) c_probe; rfl; simp [h] at h0
      -- Release temp_cur from s_park
      rcases release_temp_readers I pad (countFin temp_cur) s_park temp_cur rfl
        (fun c hc => by rw [hpin_pk]; exact hsome_t c hc)
        (fun c h1 h2 => by rw [hpin_pk]; exact hnoex_t c h1 h2)
        (fun c ⟨h1, h2⟩ => by
          by_cases hcc : c = c_probe
          · subst hcc; rw [hcp_nt] at h1; simp at h1
          · cases h2 with
            | inl h => exact hdisj_t c ⟨h1, Or.inl h⟩
            | inr h =>
              unfold isParkedOn at h; rw [hpk_pk c, beq_false_of_ne hcc] at h
              exact hdisj_t c ⟨h1, Or.inr h⟩)
        (fun c => by
          rw [hpau_pk c]
          by_cases hcc : c = c_probe
          · subst c; simp [isParkedOn, hpk_pk c_probe]
          · simp [beq_false_of_ne hcc, hpau_c c, isParkedOn, hpk_pk c])
        with ⟨s_rel, hr_rel, hpk_rel, hpad_rel, hno_rel, hpau_rel⟩
      -- Now s_rel has padCount + (i + 1) <= f paused clients, so an idle mover exists!
      have hpk_rel_cnt : countFin (isParkedOn (I.parked s_rel)) = i + 1 := by
        have heq : isParkedOn (I.parked s_rel) =
            fun c => if c == c_probe then true else isParkedOn (I.parked s0) c := by
          funext c; rw [hpk_rel]; unfold isParkedOn; rw [hpk_pk c]
          by_cases hcc : c = c_probe
          · subst hcc; simp
          · simp [beq_false_of_ne hcc, hpk_c]
        rw [heq, countFin_update_true _ _ (by rw [← hpk_c]; exact hcp_npk), inv.parked_count]
      have hpau_rel_cnt : countFin (I.paused s_rel) = padCount + (i + 1) := by
        have heq : I.paused s_rel = fun c => pad c || isParkedOn (I.parked s_rel) c := by
          funext c; rw [hpau_rel c, hpk_rel]
        rw [heq]
        have hd : ∀ c, ¬ (pad c = true ∧ isParkedOn (I.parked s_rel) c = true) := by
          intro c ⟨hp1, hp2⟩; rw [hpk_rel] at hp2; unfold isParkedOn at hp2; rw [hpk_pk c] at hp2
          by_cases hcc : c = c_probe
          · subst hcc; rw [hcp_npad] at hp1; simp at hp1
          · simp [beq_false_of_ne hcc, hpk_c] at hp2
            rcases inv.pad_all_pinned c hp1 with ⟨x, hx⟩
            cases hp0 : I.parked s0 c with
            | none => rw [hp0] at hp2; simp at hp2
            | some p => exact I.pinned_parked_disjoint s0 c ⟨by simp [hx], by simp [hp0]⟩
        rw [countFin_disjoint_union _ _ hd, inv.pad_size, hpk_rel_cnt]
      have hltB : countFin (I.paused s_rel) < B := by have := I.hB; omega
      rcases exists_of_countFin_lt hltB with ⟨c_move, hm_idle⟩
      rcases I.soloMove s_rel q0 c_move hm_idle (by omega) with
        ⟨s_final, hother_f, hneq_f, hnotroot_f, hnotpin_f, hnotres_f, hnotforb_f, hpau_f, hpin_f, hpk_f⟩
      -- Construct StageInv for s_final at stage i + 1!
      refine ⟨s_final, ?_⟩
      refine ⟨inv.X_size, ?_, inv.pad_size, ?_, ?_, ?_, ?_, inv.pad_nondesignated,
              by rw [hpin_f]; exact hno_rel, by rw [hpk_f]; exact hpk_rel_cnt,
              fun c => by rw [hpau_f, hpk_f, hpau_rel c, hpk_rel], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hXx
        have hsame : slotIsOtherRoot (I.root s_final) q0 x = slotIsOtherRoot (I.root s0) q0 x := by
          unfold slotIsOtherRoot
          apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨q, hq, hne, hqx⟩
          · have hne' : q ≠ q0 := fun heq => by subst heq; simp at hne
            rw [hother_f q hne', hr_rel, hr_pk, hother_c q hne'] at hqx; exact ⟨q, hq, hne, hqx⟩
          · have hne' : q ≠ q0 := fun heq => by subst heq; simp at hne
            refine ⟨q, hq, hne, ?_⟩; rw [hother_f q hne', hr_rel, hr_pk, hother_c q hne', hqx]
        rw [hsame]; exact inv.X_disj_other_roots x hXx
      · intro c hc; rw [hpin_f, hpad_rel c hc, hpin_pk, hpad_pin_c c hc]; exact inv.pad_all_pinned c hc
      · intro c x hc hx; rw [hpin_f, hpad_rel c hc, hpin_pk, hpad_pin_c c hc] at hx; exact inv.pad_disj_X c x hc hx
      · intro c x hc hx; rw [hpin_f] at hx
        cases hr : slotIsRoot (I.root s_final) x
        · rfl
        · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqx := beq_iff_eq.mp hq
          by_cases hqq0 : q = q0
          · subst hqq0
            have hisp : slotPinned (I.pinned s_rel) x = true :=
              List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hx⟩
            rw [hqx, hisp] at hnotpin_f; simp at hnotpin_f
          · rw [hother_f q hqq0, hr_rel, hr_pk] at hqx
            rw [hpad_rel c hc, hpin_pk] at hx
            have hnr := hpad_nr_c c x hc hx
            have hisr : slotIsRoot (I.root s_cur) x = true :=
              List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
            rw [hisr] at hnr; simp at hnr
      · intro c1 c2 x h1 h2 hx1 hx2
        rw [hpin_f, hpad_rel c1 h1, hpin_pk, hpad_pin_c c1 h1] at hx1
        rw [hpin_f, hpad_rel c2 h2, hpin_pk, hpad_pin_c c2 h2] at hx2
        exact inv.pad_inj c1 c2 x h1 h2 hx1 hx2
      · intro c h j hpk; rw [hpk_f, hpk_rel, hpk_pk c] at hpk
        by_cases hcc : c = c_probe
        · subst hcc; simp at hpk; rw [← hpk.1]; exact hcurX
        · simp [beq_false_of_ne hcc, hpk_c] at hpk; exact inv.parked_exp_in_X c h j hpk
      · intro c h j hpk heq; rw [hpk_f, hpk_rel, hpk_pk c] at hpk
        by_cases hcc : c = c_probe
        · subst c; simp at hpk
          rw [hr_rel, hr_pk] at hneq_f
          exact hneq_f (congrArg Prod.fst (heq.symm.trans hpk.1.symm))
        · simp [beq_false_of_ne hcc] at hpk
          have hne_old := hpk_disp_c c h j hpk
          have hforb : identityForbidden (I.parked s_rel) (I.root s_rel q0) (I.root s_final q0) = true :=
            List.any_eq_true.mpr ⟨c, mem_finRange_self c, by
              rw [hpk_rel, hpk_pk c, hr_rel, hr_pk, beq_false_of_ne hcc]
              simp only [Bool.false_eq_true, ↓reduceIte, hpk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨heq, hne_old⟩⟩
          rw [hforb] at hnotforb_f; simp at hnotforb_f
      · intro c1 c2 h1 h2 j1 j2 hp1 hp2 heq
        rw [hpk_f, hpk_rel, hpk_pk c1] at hp1; rw [hpk_f, hpk_rel, hpk_pk c2] at hp2
        by_cases hc1 : c1 = c_probe <;> by_cases hc2 : c2 = c_probe
        · rw [hc1, hc2]
        · subst c1; simp at hp1; simp [hc2] at hp2
          exact absurd (heq.symm.trans hp1.1.symm) (hpk_disp_c c2 h2 j2 hp2)
        · subst c2; simp at hp2; simp [hc1] at hp1
          exact absurd (heq.trans hp2.1.symm) (hpk_disp_c c1 h1 j1 hp1)
        · simp [beq_false_of_ne hc1, hpk_c] at hp1; simp [beq_false_of_ne hc2, hpk_c] at hp2
          exact inv.parked_exp_distinct c1 c2 h1 h2 j1 j2 hp1 hp2 heq
      · intro c h j hpk; rw [hpk_f, hpk_rel, hpk_pk c] at hpk
        by_cases hcc : c = c_probe
        · subst hcc; simp at hpk; rw [← hpk.2]; exact hj_out
        · simp [beq_false_of_ne hcc, hpk_c] at hpk; exact inv.parked_tgt_outside_X c h j hpk
      · intro c h j hpk
        cases hr : slotIsRoot (I.root s_final) j
        · rfl
        · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqj := beq_iff_eq.mp hq
          by_cases hqq0 : q = q0
          · subst hqq0
            rw [hpk_f] at hpk
            have hisres : slotReserved (I.parked s_rel) j = true :=
              List.any_eq_true.mpr ⟨c, mem_finRange_self c, by simp [hpk]⟩
            rw [hqj, hisres] at hnotres_f; simp at hnotres_f
          · rw [hother_f q hqq0, hr_rel, hr_pk] at hqj
            rw [hpk_f, hpk_rel, hpk_pk c] at hpk
            by_cases hcc : c = c_probe
            · subst hcc; simp at hpk
              have hisr : slotIsRoot (I.root s_cur) j_out = true :=
                List.any_eq_true.mpr ⟨q, mem_finRange_self q, by rw [hqj, hpk.2]; simp⟩
              rw [hisr] at hnr_j; simp at hnr_j
            · simp [beq_false_of_ne hcc] at hpk
              have hnr := hpk_nr_c c h j hpk
              have hisr : slotIsRoot (I.root s_cur) j = true :=
                List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqj⟩
              rw [hisr] at hnr; simp at hnr
      · intro c h j hpk
        cases hp : slotPinned (I.pinned s_final) j
        · rfl
        · exfalso; rcases List.any_eq_true.mp hp with ⟨c', _, hc'⟩; have hpc' := beq_iff_eq.mp hc'
          rw [hpin_f] at hpc'; rw [hpk_f, hpk_rel, hpk_pk c] at hpk
          by_cases hpc1 : pad c' = true
          · rw [hpad_rel c' hpc1, hpin_pk] at hpc'
            by_cases hcc : c = c_probe
            · subst hcc; simp at hpk
              have hisp : slotPinned (I.pinned s_cur) j_out = true :=
                List.any_eq_true.mpr ⟨c', mem_finRange_self c', by rw [hpc', hpk.2]; simp⟩
              rw [hisp] at hnp_j; simp at hnp_j
            · simp [beq_false_of_ne hcc, hpk_c] at hpk
              rw [hpad_pin_c c' hpc1] at hpc'
              have hnr := inv.parked_tgt_disj_pad c h j hpk
              have hisp : slotPinned (I.pinned s0) j = true :=
                List.any_eq_true.mpr ⟨c', mem_finRange_self c', beq_iff_eq.mpr hpc'⟩
              rw [hisp] at hnr; simp at hnr
          · have := hno_rel c' (by cases h : pad c' <;> simp_all)
            rw [this] at hpc'; simp at hpc'
      · intro c1 c2 h1 h2 j1 j2 hp1 hp2 heq
        rw [hpk_f, hpk_rel, hpk_pk c1] at hp1; rw [hpk_f, hpk_rel, hpk_pk c2] at hp2
        by_cases hc1 : c1 = c_probe <;> by_cases hc2 : c2 = c_probe
        · rw [hc1, hc2]
        · subst hc1; simp at hp1; simp [beq_false_of_ne hc2] at hp2
          have hisres : slotReserved (I.parked s_cur) j_out = true :=
            List.any_eq_true.mpr ⟨c2, mem_finRange_self c2, by simp [hp2, ← heq, hp1.2]⟩
          rw [hisres] at hnres_j; simp at hnres_j
        · subst hc2; simp at hp2; simp [beq_false_of_ne hc1] at hp1
          have hisres : slotReserved (I.parked s_cur) j_out = true :=
            List.any_eq_true.mpr ⟨c1, mem_finRange_self c1, by simp [hp1, heq, hp2.2]⟩
          rw [hisres] at hnres_j; simp at hnres_j
        · simp [beq_false_of_ne hc1, hpk_c] at hp1; simp [beq_false_of_ne hc2, hpk_c] at hp2
          exact inv.parked_tgt_distinct c1 c2 h1 h2 j1 j2 hp1 hp2 heq
    -- Now the actual induction on `rem`!
    intro rem
    induction rem with
    | zero =>
      intro s temp hrem hcp_nt hdisj_t htemp_ok htemp_inj hnoex hpau hother hpk hpad_pin hpad_nr hpk_nr hpk_disp hcur_us
      -- Total paused = padCount + i + countFin temp = padCount + i + countFin usable - 1 < f!
      have hp_cnt : countFin (I.paused s) = padCount + i + countFin temp := by
        have heq : I.paused s = fun c => (pad c || isParkedOn (I.parked s) c) || temp c := funext hpau
        rw [heq]
        have hd1 : ∀ c, ¬ ((pad c || isParkedOn (I.parked s) c) = true ∧ temp c = true) := by
          intro c ⟨h1, h2⟩; cases hpa : pad c
          · simp [hpa] at h1; exact hdisj_t c ⟨h2, Or.inr h1⟩
          · exact hdisj_t c ⟨h2, Or.inl hpa⟩
        have hd2 : ∀ c, ¬ (pad c = true ∧ isParkedOn (I.parked s) c = true) := by
          intro c ⟨hpa, hpk'⟩; rw [hpk] at hpk'
          rcases inv.pad_all_pinned c hpa with ⟨x, hx⟩
          cases hp0 : I.parked s0 c with
          | none => simp [isParkedOn, hp0] at hpk'
          | some p => exact I.pinned_parked_disjoint s0 c ⟨by simp [hx], by simp [hp0]⟩
        rw [countFin_disjoint_union _ _ hd1, countFin_disjoint_union _ _ hd2, inv.pad_size, hpk, inv.parked_count]
      have hcp_idle_s : I.paused s c_probe = false := by
        rw [hpau c_probe, hcp_nt, hpk, Bool.or_false]
        have hnpad : pad c_probe = false := by
          cases h : pad c_probe; rfl; exfalso; have := inv.pad_nondesignated c_probe h; omega
        have hnpk : isParkedOn (I.parked s0) c_probe = false := by
          have h0 := inv.paused_eq c_probe; rw [hc_idle] at h0
          cases h : isParkedOn (I.parked s0) c_probe; rfl; simp [h] at h0
        rw [hnpad, hnpk]; rfl
      rcases I.designatedProbe s q0 c_probe hc_des hcp_idle_s (by omega) with
        ⟨j, b, hne_j, hnr_j, hnp_j, hnres_j, hnotforb_j, _, ⟨s_park, hr_pk, hpau_pk, hpin_pk, hpk_pk⟩⟩
      -- On visit p (rem = 0), j MUST be outside X!
      have hj_out : X j = false := by
        cases hXj : X j
        · rfl
        · exfalso
          -- j is in `usable` (since hnotforb_j and j != (root s q0).1 means no parked writer expects (j, b))!
          have hj_us : usable j = true := by
            simp only [usable, hXj, Bool.true_and, List.any_eq_true, Bool.not_eq_true']
            refine ⟨b, mem_finRange_self b, ?_⟩
            cases h : (List.finRange B).any (fun c =>
              match I.parked s0 c with | some (h, _) => h == (j, b) | none => false)
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
              cases hpc : I.parked s0 c with
              | none => rw [hpc] at hc; simp at hc
              | some p =>
                rw [hpc] at hc; simp at hc
                have hne_cur : p.1 ≠ I.root s q0 := by
                  have hpk_s : I.parked s c = some p := by rw [hpk, hpc]
                  exact hpk_disp c p.1 p.2 hpk_s
                have hforb : identityForbidden (I.parked s) (I.root s q0) (j, b) = true :=
                  List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hpk, hpc]; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨hc, hne_cur⟩⟩
                rw [hforb] at hnotforb_j; simp at hnotforb_j
          -- Count of slots in `usable` pinned by `temp` is `countFin temp`, and neither `(root s q0).1` nor `j` is among them!
          let Ptmp : Fin M → Bool := fun x => (List.finRange B).any (fun c => temp c && (I.pinned s c == some x))
          have hPtmp_cnt : countFin Ptmp = countFin temp := by
            have hgen : ∀ (lc : List (Fin B)), lc.Nodup →
                countFin (fun x => lc.any (fun c => temp c && (I.pinned s c == some x))) = lc.countP temp := by
              intro lc hnd; induction lc with
              | nil => simp [countFin_false]
              | cons c t ih =>
                have hnd' := List.nodup_cons.mp hnd; have ih' := ih hnd'.2
                cases htc : temp c
                · simp only [List.countP_cons, htc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  have heq : (fun x => (c :: t).any (fun c' => temp c' && (I.pinned s c' == some x))) =
                      (fun x => t.any (fun c' => temp c' && (I.pinned s c' == some x))) := by
                    funext x; simp [List.any_cons, htc]
                  rw [heq, ih']
                · simp only [List.countP_cons, htc, ↓reduceIte]
                  rcases htemp_ok c htc with ⟨x0, hx0, _, _⟩
                  have hnot : (t.any (fun c' => temp c' && (I.pinned s c' == some x0))) = false := by
                    cases h : t.any (fun c' => temp c' && (I.pinned s c' == some x0))
                    · rfl
                    · exfalso; rcases List.any_eq_true.mp h with ⟨c', hc't, hc'e⟩
                      rcases Bool.and_eq_true_iff.mp hc'e with ⟨htc', hx'⟩
                      exact hnd'.1 (htemp_inj c' c x0 htc' htc (beq_iff_eq.mp hx') hx0 ▸ hc't)
                  have heq : (fun x => (c :: t).any (fun c' => temp c' && (I.pinned s c' == some x))) =
                      (fun x => if x == x0 then true else t.any (fun c' => temp c' && (I.pinned s c' == some x))) := by
                    funext x; simp only [List.any_cons, htc, Bool.true_and, hx0]
                    by_cases hxx : x = x0
                    · subst hxx; simp
                    · simp [beq_false_of_ne (fun h => hxx (Option.some.inj h).symm), beq_false_of_ne hxx]
                  rw [heq, countFin_update_true _ _ hnot, ih']
            exact hgen (List.finRange B) (nodup_finRange_self B)
          have hPtmp_sub : ∀ x, Ptmp x = true → usable x = true := by
            intro x hx; rcases List.any_eq_true.mp hx with ⟨c, _, hc⟩
            rcases Bool.and_eq_true_iff.mp hc with ⟨htc, hpx⟩
            rcases htemp_ok c htc with ⟨y, hy, hyu, _⟩
            rw [beq_iff_eq.mp hpx] at hy; cases hy; exact hyu
          have hcur_notP : Ptmp (I.root s q0).1 = false := by
            cases h : Ptmp (I.root s q0).1
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
              rcases Bool.and_eq_true_iff.mp hc with ⟨htc, hpx⟩
              rcases htemp_ok c htc with ⟨y, hy, _, hnr⟩
              rw [beq_iff_eq.mp hpx] at hy; cases hy
              have hisr : slotIsRoot (I.root s) (I.root s q0).1 = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by simp⟩
              rw [hisr] at hnr; simp at hnr
          have hj_notP : Ptmp j = false := by
            cases h : Ptmp j
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
              rcases Bool.and_eq_true_iff.mp hc with ⟨_, hpx⟩
              have hisp : slotPinned (I.pinned s) j = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange_self c, hpx⟩
              rw [hisp] at hnp_j; simp at hnp_j
          let Ptmp1 : Fin M → Bool := fun x => if x == (I.root s q0).1 then true else Ptmp x
          have h1 : countFin Ptmp1 = countFin temp + 1 := by
            rw [countFin_update_true _ _ hcur_notP, hPtmp_cnt]
          have hj_notP1 : Ptmp1 j = false := by simp [Ptmp1, hne_j, hj_notP]
          have h2 := countFin_insert_strict j (P := Ptmp1) (Q := usable)
            (fun x hx => by
              by_cases hxx : x = (I.root s q0).1
              · subst hxx; exact hcur_us
              · simp [Ptmp1, hxx] at hx; exact hPtmp_sub x hx)
            hj_notP1 hj_us
          omega
      have hcurX : X (I.root s q0).1 = true := (Bool.and_eq_true_iff.mp hcur_us).1
      exact hfinish s s_park temp j hj_out hnr_j hnp_j hnres_j hcurX hcp_nt hdisj_t
        (fun c hc => by rcases htemp_ok c hc with ⟨x, hx, _⟩; exact ⟨x, hx⟩)
        hnoex hpau hother hpk hpad_pin hpad_nr hpk_nr hpk_disp hr_pk hpau_pk hpin_pk hpk_pk
    | succ rem' ih =>
      intro s temp hrem hcp_nt hdisj_t htemp_ok htemp_inj hnoex hpau hother hpk hpad_pin hpad_nr hpk_nr hpk_disp hcur_us
      -- Visit 1..p-1: pin current slot with an idle reader c_r != c_probe FIRST!
      have hp_cnt : countFin (I.paused s) = padCount + i + countFin temp := by
        have heq : I.paused s = fun c => (pad c || isParkedOn (I.parked s) c) || temp c := funext hpau
        rw [heq]
        have hd1 : ∀ c, ¬ ((pad c || isParkedOn (I.parked s) c) = true ∧ temp c = true) := by
          intro c ⟨h1, h2⟩; cases hpa : pad c
          · simp [hpa] at h1; exact hdisj_t c ⟨h2, Or.inr h1⟩
          · exact hdisj_t c ⟨h2, Or.inl hpa⟩
        have hd2 : ∀ c, ¬ (pad c = true ∧ isParkedOn (I.parked s) c = true) := by
          intro c ⟨hpa, hpk'⟩; rw [hpk] at hpk'
          rcases inv.pad_all_pinned c hpa with ⟨x, hx⟩
          cases hp0 : I.parked s0 c with
          | none => simp [isParkedOn, hp0] at hpk'
          | some p => exact I.pinned_parked_disjoint s0 c ⟨by simp [hx], by simp [hp0]⟩
        rw [countFin_disjoint_union _ _ hd1, countFin_disjoint_union _ _ hd2, inv.pad_size, hpk, inv.parked_count]
      have hcp_idle_s : I.paused s c_probe = false := by
        rw [hpau c_probe, hcp_nt, hpk, Bool.or_false]
        have hnpad : pad c_probe = false := by
          cases h : pad c_probe; rfl; exfalso; have := inv.pad_nondesignated c_probe h; omega
        have hnpk : isParkedOn (I.parked s0) c_probe = false := by
          have h0 := inv.paused_eq c_probe; rw [hc_idle] at h0
          cases h : isParkedOn (I.parked s0) c_probe; rfl; simp [h] at h0
        rw [hnpad, hnpk]; rfl
      -- Pick an idle reader c_r != c_probe (countFin (paused || == c_probe) = padCount + i + t + 1 < f + 1 <= B)
      let busy_or_probe : Fin B → Bool := fun c => if c == c_probe then true else I.paused s c
      have hbp_lt : countFin busy_or_probe < B := by
        rw [countFin_update_true _ _ hcp_idle_s, hp_cnt]; have := I.hB; omega
      rcases exists_of_countFin_lt hbp_lt with ⟨c_r, hcr_ok⟩
      have hcr_ne : c_r ≠ c_probe := fun heq => by subst heq; simp [busy_or_probe] at hcr_ok
      have hcr_idle : I.paused s c_r = false := by
        simp [busy_or_probe, hcr_ne] at hcr_ok; exact hcr_ok
      rcases I.pinReader s q0 c_r hcr_idle (by omega) with
        ⟨s1, hroot1, hpaused1, hpinned1, hparked1⟩
      let temp1 : Fin B → Bool := fun c => if c == c_r then true else temp c
      have hcr_npad : pad c_r = false := by
        have h0 := hpau c_r; rw [hcr_idle] at h0; cases h : pad c_r; rfl; simp [h] at h0
      have hcr_npk : isParkedOn (I.parked s) c_r = false := by
        have h0 := hpau c_r; rw [hcr_idle] at h0; cases h : isParkedOn (I.parked s) c_r; rfl; simp [h] at h0
      have hcr_ntmp : temp c_r = false := by
        have h0 := hpau c_r; rw [hcr_idle] at h0; cases h : temp c_r; rfl; simp [h] at h0
      have ht1_cnt : countFin temp1 = countFin temp + 1 := countFin_update_true _ _ hcr_ntmp
      have hp1_cnt : countFin (I.paused s1) = padCount + i + countFin temp + 1 := by
        have heq : I.paused s1 = fun c => if c == c_r then true else I.paused s c := funext hpaused1
        rw [heq, countFin_update_true _ _ hcr_idle, hp_cnt]
      have hcp_idle1 : I.paused s1 c_probe = false := by
        rw [hpaused1 c_probe, beq_false_of_ne (Ne.symm hcr_ne)]; exact hcp_idle_s
      -- Run designatedProbe with c_probe from s1!
      rcases I.designatedProbe s1 q0 c_probe hc_des hcp_idle1 (by omega) with
        ⟨j, b, hne_j, hnr_j, hnp_j, hnres_j, hnotforb_j,
         ⟨s_com, hother_cm, hroot_cm, hpau_cm, hpin_cm, hpk_cm⟩,
         ⟨s_park, hr_pk, hpau_pk, hpin_pk, hpk_pk⟩⟩
      cases hXj : X j
      · -- Outside target! Park c_probe and finish!
        have hcurX : X (I.root s1 q0).1 = true := by rw [hroot1]; exact (Bool.and_eq_true_iff.mp hcur_us).1
        exact hfinish s1 s_park temp1 j hXj hnr_j hnp_j hnres_j hcurX
          (by simp [temp1, Ne.symm hcr_ne, hcp_nt])
          (fun c ⟨h1, h2⟩ => by
            rw [hparked1] at h2
            by_cases hcc : c = c_r
            · subst hcc; cases h2 with
              | inl h => rw [hcr_npad] at h; simp at h
              | inr h => rw [hcr_npk] at h; simp at h
            · simp [temp1, hcc] at h1; exact hdisj_t c ⟨h1, h2⟩)
          (fun c hc => by
            rw [hpinned1 c]
            by_cases hcc : c = c_r
            · subst hcc; simp
            · simp [temp1, hcc] at hc ⊢
              rcases htemp_ok c hc with ⟨x, hx, _⟩; exact ⟨x, hx⟩)
          (fun c hnp hnt => by
            rw [hpinned1 c]
            by_cases hcc : c = c_r
            · subst hcc; simp [temp1] at hnt
            · simp [temp1, hcc] at hnt ⊢; exact hnoex c hnp hnt)
          (fun c => by
            rw [hpaused1 c, hparked1]
            by_cases hcc : c = c_r
            · subst hcc; simp [temp1]
            · simp [temp1, hcc, hpau c])
          (fun q hq => by rw [hroot1]; exact hother q hq)
          (hparked1.trans hpk)
          (fun c hc => by
            rw [hpinned1 c]
            have hne : c ≠ c_r := fun heq => by rw [heq, hcr_npad] at hc; simp at hc
            simp [beq_false_of_ne hne, hpad_pin c hc])
          (fun c x hc hx => by
            rw [hpinned1 c] at hx; rw [hroot1]
            have hne : c ≠ c_r := fun heq => by rw [heq, hcr_npad] at hc; simp at hc
            simp [beq_false_of_ne hne] at hx; exact hpad_nr c x hc hx)
          (fun c h j' hpk' => by rw [hparked1] at hpk'; rw [hroot1]; exact hpk_nr c h j' hpk')
          (fun c h j' hpk' => by rw [hparked1] at hpk'; rw [hroot1]; exact hpk_disp c h j' hpk')
          hr_pk hpau_pk hpin_pk hpk_pk
      · -- Inside target! Commit c_probe (s_com) and recurse with rem'!
        have hj_us : usable j = true := by
          simp only [usable, hXj, Bool.true_and, List.any_eq_true, Bool.not_eq_true']
          refine ⟨b, mem_finRange_self b, ?_⟩
          cases h : (List.finRange B).any (fun c =>
            match I.parked s0 c with | some (h, _) => h == (j, b) | none => false)
          · rfl
          · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
            cases hpc : I.parked s0 c with
            | none => rw [hpc] at hc; simp at hc
            | some p =>
              rw [hpc] at hc; simp at hc
              have hne_cur : p.1 ≠ I.root s1 q0 := by
                rw [hroot1]; exact hpk_disp c p.1 p.2 (by rw [hpk, hpc])
              have hforb : identityForbidden (I.parked s1) (I.root s1 q0) (j, b) = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hparked1, hpk, hpc]; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨hc, hne_cur⟩⟩
              rw [hforb] at hnotforb_j; simp at hnotforb_j
        exact ih s_com temp1 (by omega)
          (by simp [temp1, Ne.symm hcr_ne, hcp_nt])
          (fun c ⟨h1, h2⟩ => by
            rw [hpk_cm, hparked1] at h2
            by_cases hcc : c = c_r
            · subst hcc; cases h2 with
              | inl h => rw [hcr_npad] at h; simp at h
              | inr h => rw [hcr_npk] at h; simp at h
            · simp [temp1, hcc] at h1; exact hdisj_t c ⟨h1, h2⟩)
          (fun c hc => by
            rw [hpin_cm, hpinned1 c]
            by_cases hcc : c = c_r
            · subst hcc; simp only [beq_self_eq_true, ↓reduceIte]
              refine ⟨(I.root s q0).1, rfl, hcur_us, ?_⟩
              cases hr : slotIsRoot (I.root s_com) (I.root s q0).1
              · rfl
              · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqx := beq_iff_eq.mp hq
                by_cases hqq0 : q = q0
                · subst hqq0; rw [hroot_cm] at hqx; rw [hroot1] at hne_j; exact hne_j hqx
                · rw [hother_cm q hqq0, hroot1] at hqx; exact hqq0 (I.roots_distinct s q q0 hqx)
            · simp only [temp1, beq_false_of_ne hcc, Bool.false_eq_true, ↓reduceIte] at hc ⊢
              rcases htemp_ok c hc with ⟨x, hx, hxu, hnr⟩
              refine ⟨x, hx, hxu, ?_⟩
              cases hr : slotIsRoot (I.root s_com) x
              · rfl
              · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqx := beq_iff_eq.mp hq
                by_cases hqq0 : q = q0
                · subst hqq0; rw [hroot_cm] at hqx
                  have hisp : slotPinned (I.pinned s1) j = true :=
                    List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hpinned1 c, beq_false_of_ne hcc]; simp [hx, hqx.symm]⟩
                  rw [hisp] at hnp_j; simp at hnp_j
                · rw [hother_cm q hqq0, hroot1] at hqx
                  have hisr : slotIsRoot (I.root s) x = true :=
                    List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
                  rw [hisr] at hnr; simp at hnr)
          (fun c1 c2 x h1 h2 hx1 hx2 => by
            rw [hpin_cm, hpinned1 c1] at hx1; rw [hpin_cm, hpinned1 c2] at hx2
            by_cases hc1 : c1 = c_r <;> by_cases hc2 : c2 = c_r
            · rw [hc1, hc2]
            · subst c1; simp at hx1; simp [hc2] at hx2; simp [temp1, hc2] at h2
              rcases htemp_ok c2 h2 with ⟨y, hy, _, hnr⟩; rw [hx2] at hy; cases hy
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [hx1]; simp⟩
              rw [hisr] at hnr; simp at hnr
            · subst c2; simp at hx2; simp [hc1] at hx1; simp [temp1, hc1] at h1
              rcases htemp_ok c1 h1 with ⟨y, hy, _, hnr⟩; rw [hx1] at hy; cases hy
              have hisr : slotIsRoot (I.root s) x = true :=
                List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by rw [hx2]; simp⟩
              rw [hisr] at hnr; simp at hnr
            · simp [hc1] at hx1; simp [hc2] at hx2
              simp [temp1, hc1] at h1; simp [temp1, hc2] at h2
              exact htemp_inj c1 c2 x h1 h2 hx1 hx2)
          (fun c hnp hnt => by
            rw [hpin_cm, hpinned1 c]
            by_cases hcc : c = c_r
            · subst hcc; simp [temp1] at hnt
            · simp [temp1, hcc] at hnt ⊢; exact hnoex c hnp hnt)
          (fun c => by
            rw [hpau_cm, hpaused1 c, hpk_cm, hparked1]
            by_cases hcc : c = c_r
            · subst hcc; simp [temp1]
            · simp [temp1, hcc, hpau c])
          (fun q hq => by rw [hother_cm q hq, hroot1]; exact hother q hq)
          (by rw [hpk_cm, hparked1, hpk])
          (fun c hc => by
            rw [hpin_cm, hpinned1 c]
            have hne : c ≠ c_r := fun heq => by rw [heq, hcr_npad] at hc; simp at hc
            simp [beq_false_of_ne hne, hpad_pin c hc])
          (fun c x hc hx => by
            rw [hpin_cm, hpinned1 c] at hx
            have hne : c ≠ c_r := fun heq => by rw [heq, hcr_npad] at hc; simp at hc
            simp [beq_false_of_ne hne] at hx
            cases hr : slotIsRoot (I.root s_com) x
            · rfl
            · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqx := beq_iff_eq.mp hq
              by_cases hqq0 : q = q0
              · subst hqq0; rw [hroot_cm] at hqx
                have hisp : slotPinned (I.pinned s1) j = true :=
                  List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hpinned1 c, beq_false_of_ne hne]; simp [hx, hqx.symm]⟩
                rw [hisp] at hnp_j; simp at hnp_j
              · rw [hother_cm q hqq0, hroot1] at hqx
                have hnr := hpad_nr c x hc hx
                have hisr : slotIsRoot (I.root s) x = true :=
                  List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqx⟩
                rw [hisr] at hnr; simp at hnr)
          (fun c h j' hpk' => by
            rw [hpk_cm, hparked1] at hpk'
            cases hr : slotIsRoot (I.root s_com) j'
            · rfl
            · exfalso; rcases List.any_eq_true.mp hr with ⟨q, _, hq⟩; have hqj := beq_iff_eq.mp hq
              by_cases hqq0 : q = q0
              · subst hqq0; rw [hroot_cm] at hqj
                have hisres : slotReserved (I.parked s1) j = true :=
                  List.any_eq_true.mpr ⟨c, mem_finRange_self c, by rw [hparked1, hpk']; simp [hqj.symm]⟩
                rw [hisres] at hnres_j; simp at hnres_j
              · rw [hother_cm q hqq0, hroot1] at hqj
                have hnr := hpk_nr c h j' hpk'
                have hisr : slotIsRoot (I.root s) j' = true :=
                  List.any_eq_true.mpr ⟨q, mem_finRange_self q, beq_iff_eq.mpr hqj⟩
                rw [hisr] at hnr; simp at hnr)
          (fun c h j' hpk' heq => by
            rw [hpk_cm, hparked1] at hpk'; rw [hroot_cm] at heq
            have hne_old := hpk_disp c h j' hpk'
            have hforb : identityForbidden (I.parked s1) (I.root s1 q0) (j, b) = true :=
              List.any_eq_true.mpr ⟨c, mem_finRange_self c, by
                rw [hparked1, hroot1]; simp only [hpk', Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨heq, hne_old⟩⟩
            rw [hforb] at hnotforb_j; simp at hnotforb_j)
          (by rw [hroot_cm]; exact hj_us)
  -- Check that `(root s0 q0).1` is in `usable` (since `inv.parked_exp_displaced` says no parked writer expects `root s0 q0`!)
  have hcur_us0 : usable (I.root s0 q0).1 = true := by
    simp only [usable, hin0, Bool.true_and, List.any_eq_true, Bool.not_eq_true']
    refine ⟨(I.root s0 q0).2, mem_finRange_self _, ?_⟩
    cases h : (List.finRange B).any (fun c =>
      match I.parked s0 c with | some (h, _) => h == ((I.root s0 q0).1, (I.root s0 q0).2) | none => false)
    · rfl
    · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
      cases hpc : I.parked s0 c with
      | none => rw [hpc] at hc; simp at hc
      | some p =>
        rw [hpc] at hc; simp at hc
        exact inv.parked_exp_displaced c p.1 p.2 hpc hc
  have hpos_us : 1 ≤ countFin usable := by
    have h1 := countFin_insert_strict (I.root s0 q0).1 (P := fun _ => false) (Q := usable)
      (fun _ h => by simp at h) rfl hcur_us0
    rw [countFin_false] at h1; omega
  exact hprobe_loop (countFin usable - 1) s0 (fun _ => false)
    (by rw [countFin_false]; omega) rfl
    (fun _ ⟨h, _⟩ => by simp at h)
    (fun _ h => by simp at h)
    (fun _ _ _ h => by simp at h)
    (fun c hnp _ => inv.no_extra_readers c hnp)
    (fun c => by rw [inv.paused_eq c, Bool.or_false])
    (fun _ _ => rfl) rfl (fun _ _ => rfl)
    inv.pad_disj_roots inv.parked_tgt_disj_roots inv.parked_exp_displaced hcur_us0

/--
  Inductive stage climbing from `i = 0` to `i = k * T`, followed by `stage_K_contradiction`.
-/
theorem adversary_from_stage0 {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (q0 : Fin R) (X : Fin M → Bool) (pad : Fin B → Bool)
    (k padCount : Nat) (hM : M = R + f + k)
    (hbK : padCount + k * T ≤ f) (hKd : k * T ≤ d)
    (s0 : I.State) (inv0 : StageInv I q0 X pad k padCount 0 s0) : False := by
  have hclimb : ∀ i, i ≤ k * T → ∃ s : I.State, StageInv I q0 X pad k padCount i s := by
    intro i
    induction i with
    | zero => intro _; exact ⟨s0, inv0⟩
    | succ i ih =>
      intro hle
      rcases ih (by omega) with ⟨si, invi⟩
      rcases force_entry I q0 X pad k padCount i hM (by omega) si invi with ⟨s_in, inv_in, hin⟩
      exact force_exit_target I q0 X pad k padCount i hM hbK (by omega) (by omega) s_in inv_in hin
  rcases hclimb (k * T) (Nat.le_refl _) with ⟨sK, invK⟩
  exact stage_K_contradiction I q0 X pad k padCount hM hbK sK invK

/--
  **Unified Adaptive + Reader-Padding Lower Bound (Theorem 1):**
  For any `R >= 1, T >= 1, f >= 0, B >= f + 1, d <= B`, and ANY `M < capacity R f T d`,
  no valid implementation (`AdversaryInterface R M T f B d`) exists.
-/
theorem capacity_lower_bound {R M T f B d : Nat}
    (I : AdversaryInterface R M T f B d)
    (hM : M < capacity R f T d) : False := by
  rcases subthreshold_cases hM with hbasic | ⟨k, hk1, hk_le, hMeq⟩
  · exact basic_lower_bound I hbasic
  · let q0 : Fin R := ⟨0, I.hR⟩
    -- Unify §3.2 (d >= f => padCount = 0) and §3.3 (d < f => padCount = f - d)!
    let padCount := f - Nat.min d f
    have hK_le_min : k * T ≤ Nat.min d f := adversary_K_le_f hk_le
    have hpad_K : padCount + k * T ≤ f := by
      have h1 : Nat.min d f ≤ f := Nat.min_le_right d f
      have h2 : padCount = f - Nat.min d f := rfl
      omega
    have hK_le_d : k * T ≤ d := by
      have : Nat.min d f ≤ d := Nat.min_le_left d f
      omega
    -- Build `padCount` nondesignated padding readers (if d >= f then padCount = 0, trivial;
    -- if d < f then padCount = f - d and d + padCount = f < f + 1 <= B!)
    have hmin_lt : d + padCount < B ∨ padCount = 0 := by
      by_cases hdf : d ≤ f
      · left; have : Nat.min d f = d := Nat.min_eq_left hdf; have := I.hB; omega
      · right; have : Nat.min d f = f := Nat.min_eq_right (by omega); omega
    have hpad_build : ∃ (s0 : I.State) (pad : Fin B → Bool),
        countFin pad = padCount ∧
        (∀ c, pad c = true → d ≤ c.val) ∧
        (∀ c, I.paused s0 c = pad c) ∧
        (∀ c, I.parked s0 c = none) ∧
        (∀ c, pad c = true → ∃ x, I.pinned s0 c = some x) ∧
        (∀ c, pad c = false → I.pinned s0 c = none) ∧
        (∀ c1 c2 x, pad c1 = true → pad c2 = true →
          I.pinned s0 c1 = some x → I.pinned s0 c2 = some x → c1 = c2) ∧
        countFin (slotPinned (I.pinned s0)) = padCount ∧
        (∀ x, slotPinned (I.pinned s0) x = true → slotIsRoot (I.root s0) x = false) := by
      cases hmin_lt with
      | inl hlt =>
        exact build_pinned_readers_filtered I q0 d padCount (by omega) hlt
      | inr hz =>
        rw [hz]
        refine ⟨I.init, fun _ => false, countFin_false B, fun _ h => by simp at h,
                I.init_no_paused, I.init_no_parked, fun _ h => by simp at h,
                fun c _ => I.init_no_pinned c, fun _ _ _ h => by simp at h, ?_, ?_⟩
        · have heq : slotPinned (I.pinned I.init) = fun _ => false := by
            funext x; unfold slotPinned
            cases h : (List.finRange B).any (fun c => I.pinned I.init c == some x)
            · rfl
            · exfalso; rcases List.any_eq_true.mp h with ⟨c, _, hc⟩
              rw [I.init_no_pinned c] at hc; simp at hc
          rw [heq, countFin_false]
        · intro x hx; unfold slotPinned at hx
          rcases List.any_eq_true.mp hx with ⟨c, _, hc⟩
          rw [I.init_no_pinned c] at hc; simp at hc
    rcases hpad_build with ⟨s0, pad, hpad_cnt, hpad_nd, hpau0, hpk0, hpad_some, hpad_none, hpad_inj, hpin_cnt, hpin_disj⟩
    -- Choose fixed set X of size k avoiding the R - 1 untouched roots and the `padCount` padding-pinned slots!
    let Avoid : Fin M → Bool := fun x => slotIsOtherRoot (I.root s0) q0 x || slotPinned (I.pinned s0) x
    have hAvoid_cnt : countFin Avoid ≤ (R - 1) + padCount := by
      have hu := countFin_union_le (slotIsOtherRoot (I.root s0) q0) (slotPinned (I.pinned s0))
      have hor_le : countFin (slotIsOtherRoot (I.root s0) q0) + 1 ≤ R := by
        have hsub : ∀ x, slotIsOtherRoot (I.root s0) q0 x = true → slotIsRoot (I.root s0) x = true := by
          intro x hx; rcases List.any_eq_true.mp hx with ⟨q, hq, hqa⟩
          rcases Bool.and_eq_true_iff.mp hqa with ⟨_, hqx⟩
          exact List.any_eq_true.mpr ⟨q, hq, hqx⟩
        have hnot0 : slotIsOtherRoot (I.root s0) q0 (I.root s0 q0).1 = false := by
          cases h : slotIsOtherRoot (I.root s0) q0 (I.root s0 q0).1
          · rfl
          · exfalso; rcases List.any_eq_true.mp h with ⟨q, _, hqa⟩
            rcases Bool.and_eq_true_iff.mp hqa with ⟨hne, hqx⟩
            have heq := I.roots_distinct s0 q q0 (beq_iff_eq.mp hqx)
            subst heq; simp at hne
        have his0 : slotIsRoot (I.root s0) (I.root s0 q0).1 = true :=
          List.any_eq_true.mpr ⟨q0, mem_finRange_self q0, by simp⟩
        have h1 := countFin_insert_strict (I.root s0 q0).1 hsub hnot0 his0
        rw [countFin_roots _ (I.roots_distinct s0)] at h1; exact h1
      have hR1 := I.hR
      change countFin (fun x => slotIsOtherRoot (I.root s0) q0 x || slotPinned (I.pinned s0) x) ≤ (R - 1) + padCount
      omega
    rcases exists_subset_avoiding Avoid k (by omega) with ⟨X, hX_cnt, hX_av⟩
    have inv0 : StageInv I q0 X pad k padCount 0 s0 := by
      refine ⟨hX_cnt,
              fun x hx => by have := hX_av x hx; unfold Avoid at this; cases h : slotIsOtherRoot (I.root s0) q0 x <;> simp_all,
              hpad_cnt, hpad_some,
              fun c x hc hx => by
                cases hXx : X x
                · rfl
                · exfalso; have := hX_av x hXx; unfold Avoid at this
                  have hisp : slotPinned (I.pinned s0) x = true :=
                    List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hx⟩
                  rw [hisp] at this; simp at this,
              fun c x hc hx => hpin_disj x (List.any_eq_true.mpr ⟨c, mem_finRange_self c, beq_iff_eq.mpr hx⟩),
              hpad_inj, hpad_nd, hpad_none,
              by have heq : isParkedOn (I.parked s0) = fun _ => false := by funext c; simp [isParkedOn, hpk0 c]
                 rw [heq, countFin_false],
              fun c => by rw [hpau0 c]; simp [isParkedOn, hpk0 c],
              fun c _ _ h => by rw [hpk0 c] at h; simp at h,
              fun c _ _ h => by rw [hpk0 c] at h; simp at h,
              fun c1 _ _ _ _ _ h => by rw [hpk0 c1] at h; simp at h,
              fun c _ _ h => by rw [hpk0 c] at h; simp at h,
              fun c _ _ h => by rw [hpk0 c] at h; simp at h,
              fun c _ _ h => by rw [hpk0 c] at h; simp at h,
              fun c1 _ _ _ _ _ h => by rw [hpk0 c1] at h; simp at h⟩
    exact adversary_from_stage0 I q0 X pad k padCount hMeq hpad_K hK_le_d s0 inv0


/--
  **Restricted-Root Lower Bound Projection (`restricted_root_lower_bound`)**:
  Exercising one root while the remaining `R - 1` live slots remain fixed projects an
  `AdversaryInterface 1 (M - (R - 1)) T f B d` into the general `R`-root capacity bound
  `capacity R f T d ≤ M`.
-/
theorem restricted_root_lower_bound {R M T f B d : Nat}
    (hR : 1 ≤ R) (hslots : R ≤ M)
    (I : AdversaryInterface 1 (M - (R - 1)) T f B d) :
    capacity R f T d ≤ M := by
  have h : capacity 1 f T d ≤ M - (R - 1) :=
    Nat.le_of_not_gt (fun hlt => capacity_lower_bound I hlt)
  unfold capacity at *
  omega

end B2
