/-
  B2 · Stage 2B · Layer 1: Finite-Set & Capacity Arithmetic (Sections 2, 3 and 5)
  Zero external dependencies (pure Lean 4.15.0 stdlib).
-/

namespace B2

/-- Exact shared payload slot capacity M*(R, f, T, d) = R + f + 1 + min(d, f) / T. -/
def capacity (R f T d : Nat) : Nat :=
  R + f + 1 + Nat.min d f / T

/-- Exact directory / nonroot spare count S*(f, T, d) = f + 1 + min(d, f) / T. -/
def spares (f T d : Nat) : Nat :=
  f + 1 + Nat.min d f / T

theorem capacity_eq_roots_add_spares (R f T d : Nat) :
    capacity R f T d = R + spares f T d := by
  unfold capacity spares
  omega

/-- Endpoint 1 (Theorem 1, target retention): when d >= f, M*(d) = R + f + 1 + f / T. -/
theorem capacity_retention_endpoint {R f T d : Nat} (hd : f ≤ d) :
    capacity R f T d = R + f + 1 + f / T := by
  unfold capacity
  have hmin : Nat.min d f = f := Nat.min_eq_right hd
  rw [hmin]

/-- Endpoint 2 (Theorem 2, target release): when d = 0, M*(0) = R + f + 1 for every T >= 1. -/
theorem capacity_release_endpoint (R f T : Nat) :
    capacity R f T 0 = R + f + 1 := by
  unfold capacity
  simp

/-- Minimum physical capacity R + f + 1 suffices iff min(d, f) < T (i.e., T >= min(d, f) + 1). -/
theorem capacity_minimal_iff {R f T d : Nat} (hT : 1 ≤ T) :
    capacity R f T d = R + f + 1 ↔ Nat.min d f < T := by
  unfold capacity
  constructor
  · intro h
    have hdiv : Nat.min d f / T = 0 := by omega
    have hmod := Nat.div_add_mod (Nat.min d f) T
    have hlt := Nat.mod_lt (Nat.min d f) (by omega : 0 < T)
    rw [hdiv] at hmod
    omega
  · intro hlt
    have hdiv : Nat.min d f / T = 0 := Nat.div_eq_of_lt hlt
    omega

/-- At T = 1 and d >= f, capacity is R + 2f + 1. -/
theorem capacity_T1_retention {R f d : Nat} (hd : f ≤ d) :
    capacity R f 1 d = R + 2 * f + 1 := by
  rw [capacity_retention_endpoint hd]
  simp
  omega

/-- Monotonicity of natural division in the numerator. -/
theorem nat_div_le_div_right {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hpos : 0 < c := Nat.pos_of_ne_zero hc
    have hlt : a < c * (b / c + 1) := by
      have hdm := Nat.div_add_mod b c
      have hrm := Nat.mod_lt b hpos
      have hexp : c * (b / c + 1) = c * (b / c) + c := Nat.mul_succ c (b / c)
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- Monotonicity of capacity in d. -/
theorem capacity_mono_d {R f T d1 d2 : Nat} (hd : d1 ≤ d2) :
    capacity R f T d1 ≤ capacity R f T d2 := by
  unfold capacity
  have hmin : Nat.min d1 f ≤ Nat.min d2 f := by
    simp only [Nat.min_def]
    split <;> split <;> omega
  have hdiv : Nat.min d1 f / T ≤ Nat.min d2 f / T := nat_div_le_div_right hmin
  omega

/--
  Core Progress Charge Inequality (§5):
  With a = min(d, f), T >= 1, and u <= f stopped nondesignated issuers charged only
  a nonroot identity:
    (f - u) + (a + u) / T <= f + a / T < S*(f, T, d).
-/
theorem progress_charge_bound {f T d u : Nat} (hT : 1 ≤ T) (hu : u ≤ f) :
    (f - u) + (Nat.min d f + u) / T ≤ f + Nat.min d f / T := by
  let a := Nat.min d f
  have h1 : (a + u) / T ≤ a / T + u := by
    have hmul : a + u < T * (a / T + u + 1) := by
      have hrem : a % T < T := Nat.mod_lt a (by omega)
      have hdiv : a = T * (a / T) + a % T := (Nat.div_add_mod a T).symm
      have huT : u ≤ T * u := Nat.le_mul_of_pos_left u (by omega : 0 < T)
      have hexp : T * (a / T + u + 1) = T * (a / T) + T * u + T := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hmul)
  change (f - u) + (a + u) / T ≤ f + a / T
  omega

/-- Strict version: permanent charges leave at least one unblocked nonroot spare (< S). -/
theorem progress_charge_strict_lt_spares {f T d u : Nat} (hT : 1 ≤ T) (hu : u ≤ f) :
    (f - u) + (Nat.min d f + u) / T < spares f T d := by
  have h := progress_charge_bound (d := d) hT hu
  unfold spares
  omega

/--
  Adversary Stage Budget Lemma (§3.2):
  For 1 <= k <= f / T, let K = k * T. Then K <= f, and for any stage i < K,
  if p <= K - i, then i + p <= f.
-/
theorem adversary_K_le_f {f T k : Nat} (hk : k ≤ f / T) :
    k * T ≤ f := by
  have h1 : k * T ≤ (f / T) * T := Nat.mul_le_mul_right T hk
  have h2 : (f / T) * T ≤ f := Nat.div_mul_le_self f T
  omega

theorem adversary_stage_budget {f T k i p : Nat}
    (hk : k ≤ f / T) (hp : p ≤ k * T - i) (hi : i < k * T) :
    i + p ≤ f := by
  have hKf := adversary_K_le_f hk
  omega

/--
  Subthreshold Classification (§3.2 & §3.3):
  Every capacity M strictly below M*(R, f, T, d) either violates the basic bound M < R + f + 1,
  or satisfies M = R + f + k for a unique k with 1 <= k <= min(d, f) / T.
-/
theorem subthreshold_cases {R f T d M : Nat} (hM : M < capacity R f T d) :
    M < R + f + 1 ∨ ∃ k, 1 ≤ k ∧ k ≤ Nat.min d f / T ∧ M = R + f + k := by
  unfold capacity at hM
  by_cases hbasic : M < R + f + 1
  · exact Or.inl hbasic
  · right
    refine ⟨M - (R + f), by omega, by omega, by omega⟩

/--
  Paper deductions (§5) and all 10 Stage 2A roadmap capacity thresholds checked by decide.
-/
theorem paper_deductions_R2_f6_T2 :
    capacity 2 6 2 0 = 9 ∧
    capacity 2 6 2 2 = 10 ∧
    capacity 2 6 2 4 = 11 ∧
    capacity 2 6 2 6 = 12 := by
  decide

theorem roadmap_capacities :
    capacity 1 0 1 0 = 2 ∧
    capacity 1 1 1 0 = 3 ∧
    capacity 1 1 1 2 = 4 ∧
    capacity 2 1 1 0 = 4 ∧
    capacity 1 2 1 1 = 5 ∧
    capacity 1 2 2 2 = 5 := by
  decide

/-! ### Finite-Set Pigeonhole / Counting Helpers on `Fin n` -/

/-- Count elements of `Fin n` satisfying a decidable predicate `P`. -/
def countFin {n : Nat} (P : Fin n → Bool) : Nat :=
  (List.finRange n).countP P

theorem mem_finRange_self {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨x.val, by simp [List.length_finRange], by simp⟩

theorem nodup_finRange_self (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  simp only [List.getElem_finRange] at heq
  have hval : i = j := Fin.mk.inj heq
  omega

theorem countFin_le (n : Nat) (P : Fin n → Bool) : countFin P ≤ n := by
  unfold countFin
  calc (List.finRange n).countP P
      ≤ (List.finRange n).length := List.countP_le_length P
    _ = n := List.length_finRange n

theorem countFin_compl {n : Nat} (P : Fin n → Bool) :
    countFin P + countFin (fun x => !P x) = n := by
  unfold countFin
  have h : ∀ (l : List (Fin n)), l.countP P + l.countP (fun x => !P x) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a <;> simp [List.countP_cons, hPa] <;> omega
  rw [h, List.length_finRange n]

theorem exists_of_countFin_lt {n : Nat} {P : Fin n → Bool} (h : countFin P < n) :
    ∃ x : Fin n, P x = false := by
  have hc := countFin_compl P
  have hpos : 0 < countFin (fun x => !P x) := by omega
  unfold countFin at hpos
  have hex : ∃ x ∈ List.finRange n, (!P x) = true := List.countP_pos_iff.mp hpos
  rcases hex with ⟨x, _, hx⟩
  exact ⟨x, by cases hPx : P x <;> simp_all⟩

theorem exists_of_countFin_pos {n : Nat} {P : Fin n → Bool} (h : 0 < countFin P) :
    ∃ x : Fin n, P x = true := by
  unfold countFin at h
  have hex : ∃ x ∈ List.finRange n, P x = true := List.countP_pos_iff.mp h
  rcases hex with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

theorem countFin_mono {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ x, P x = true → Q x = true) :
    countFin P ≤ countFin Q := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)), l.countP P ≤ l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a
      · simp [List.countP_cons, hPa]
        cases hQa : Q a <;> simp <;> omega
      · have hQa := h a hPa
        simp [List.countP_cons, hPa, hQa]
        omega
  exact hgen (List.finRange n)

theorem countFin_union_le {n : Nat} (P Q : Fin n → Bool) :
    countFin (fun x => P x || Q x) ≤ countFin P + countFin Q := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)),
      l.countP (fun x => P x || Q x) ≤ l.countP P + l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a <;> cases hQa : Q a <;> simp [List.countP_cons, hPa, hQa] <;> omega
  exact hgen (List.finRange n)

theorem countFin_insert_strict {n : Nat} {P Q : Fin n → Bool} (x0 : Fin n)
    (hsub : ∀ x, P x = true → Q x = true)
    (hnew : P x0 = false) (hQx0 : Q x0 = true) :
    countFin P + 1 ≤ countFin Q := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)), x0 ∈ l → l.Nodup →
      l.countP P + 1 ≤ l.countP Q := by
    intro l hmem hnd
    induction l with
    | nil => simp at hmem
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        have htail : t.countP P ≤ t.countP Q := by
          clear ih hnd hnd' hmem
          induction t with
          | nil => simp
          | cons b bs iht =>
            cases hPb : P b
            · simp [List.countP_cons, hPb]; cases Q b <;> simp <;> omega
            · have hQb := hsub b hPb; simp [List.countP_cons, hPb, hQb]; omega
        simp [List.countP_cons, hnew, hQx0]
        omega
      | inr hmt =>
        have ih' := ih hmt hnd'.2
        cases hPa : P a
        · simp [List.countP_cons, hPa]; cases Q a <;> simp <;> omega
        · have hQa := hsub a hPa; simp [List.countP_cons, hPa, hQa]; omega
  exact hgen (List.finRange n) (mem_finRange_self x0) (nodup_finRange_self n)

/-- Counting slots exhausted by m distinct identity exclusions:
    if `full x` implies `countFin (P x) = m`, then
    `countFin full * m ≤ ∑ x, countFin (P x)`. -/
theorem countFin_exhausted_mul_le_sum {n m : Nat} (P : Fin n → Fin m → Bool)
    (full : Fin n → Bool)
    (h : ∀ x : Fin n, full x = true → countFin (P x) = m) :
    countFin full * m ≤
      (List.finRange n).foldl (fun acc x => acc + countFin (P x)) 0 := by
  have hgen : ∀ (l : List (Fin n)) (init : Nat),
      init + l.countP full * m ≤
        l.foldl (fun acc x => acc + countFin (P x)) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.countP_cons]
      cases hfa : full a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have step := ih (init + countFin (P a))
        omega
      · simp only [↓reduceIte]
        have hfull : countFin (P a) = m := h a hfa
        have step := ih (init + countFin (P a))
        rw [hfull] at step ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have h0 := hgen (List.finRange n) 0
  rw [Nat.zero_add] at h0
  exact h0

end B2
