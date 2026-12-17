import B2.Arithmetic
import B2.Protocol
import B2.Safety

/-!
# B2 Stage 2B — §5 Progress, Charge Accounting, Scheduling, and Liveness

This module formalizes **§5 (Progress under `f` Permanent Stops)** and
**§5 (Helper-Free Retention Endpoint)** on top of the general `(R, S, T, f, B, P, d)`
protocol model in `B2.Protocol` and its inductive invariant `JointInv` in `B2.Safety`.

## Structure & Epistemic Classification
1. **Finite-Set Counting Helpers (`countFin_le_of_inj`, `countFin_exhausted_bound`)**:
   Pure finite-set injection and pigeonhole lemmas over `Fin n`, proving:
   - If `f : Fin n → Fin m` is injective on `{x | P x = true}` and maps into `{y | Q y = true}`,
     then `countFin P ≤ countFin Q`.
   - If `k` distinct slots each have all `T` tags matched by distinct records in a set `Q`
     of size `N`, then `k * T ≤ N`, hence `k ≤ N / T`.
2. **Permanent Stop Budget & Stabilized State (`StopBudget`, `StabilizedState`)**:
   Explicitly models a subset `stopped : Fin cfg.B → Bool` of at most `f` permanently
   stopped clients (`countFin stopped ≤ cfg.f`), along with the stabilized configuration
   reached after active helpers clear transient cancelable states (`PREP`, `STAGED`,
   `CANCELED`), finish pending offers (`OFFER`), and unpin active readers.
3. **§5 Permanent Charge Accounting & Clean Free Slot Existence (`exists_clean_free_slot`)**:
   Using `JointInv` (`slot_conservation`, `owed_distinct`, `dir_busy_owner`, `heldDir_unique`)
   and the exact arithmetic inequality `progress_charge_strict_lt_spares`:
     `(f - u) + (min(d, f) + u) / T ≤ f + min(d, f) / T < S`,
   proves that in EVERY reachable stabilized state under `≤ f` permanent stops, there
   exists a directory entry `i : Fin cfg.S`, slot `j : Fin cfg.M`, and tag `b : Fin cfg.T`
   such that:
   - `s.D i = .free j` and `s.owed i = some j`,
   - `∀ u, s.A u ≠ .pin j` (unpinned),
   - `isCleanFor s q (j, b)` (fresh/clean for root `q`).
4. Constructive commit enablement proves a three-step path for a designated
   client owning an idle lease. There is no corresponding release-path result.
5. FairService assumes eventual stabilization or a commit from every index and
   a future commit from each stabilized state with an available slot. The
   resulting conditional recurrence does not prove response progress from
   process fairness.
-/

namespace B2

/-! ## Section 1: Finite-Set Injection & Tag-Exhaustion Counting Lemmas -/

/-- Removing one element `x0` with `P x0 = true` drops `countP P` by 1 on a `Nodup` list. -/
private theorem list_countP_erase {α : Type} [DecidableEq α]
    (l : List α) (P : α → Bool) (x0 : α) (hmem : x0 ∈ l) (hnd : l.Nodup)
    (hP : P x0 = true) :
    (l.erase x0).countP P + 1 = l.countP P := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases ha : a = x0
    · subst ha
      simp [List.erase_cons_head, List.countP_cons, hP]
    · have hbeq : (a == x0) = false := beq_false_of_ne ha
      have hmt : x0 ∈ t := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h.symm ha
        | inr h => exact h
      have ih' := ih hmt hnd'.2
      simp [List.erase_cons, hbeq, List.countP_cons]
      cases P a <;> simp <;> omega

private theorem list_mem_erase_of_ne {α : Type} [DecidableEq α]
    {l : List α} {x y : α} (hmem : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    by_cases ha : a = y
    · subst ha
      simp only [List.erase_cons_head]
      cases List.mem_cons.mp hmem with
      | inl h => exact absurd h hne
      | inr h => exact h
    · have hbeq : (a == y) = false := beq_false_of_ne ha
      simp only [List.erase_cons, hbeq]
      cases List.mem_cons.mp hmem with
      | inl h => subst h; exact List.mem_cons_self _ _
      | inr h => exact List.mem_cons_of_mem _ (ih h)

private theorem list_nodup_erase {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (y : α) : (l.erase y).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases ha : a = y
    · subst ha; simp [List.erase_cons_head, hnd'.2]
    · have hbeq : (a == y) = false := beq_false_of_ne ha
      simp only [List.erase_cons, hbeq]
      refine List.nodup_cons.mpr ⟨?_, ih hnd'.2⟩
      intro hmem
      exact hnd'.1 (List.mem_of_mem_erase hmem)

/-- General list injection bound: if `f` maps `{x ∈ l1 | P x}` injectively into
    `{y ∈ l2 | Q y}` where `l1` and `l2` are `Nodup`, then `l1.countP P ≤ l2.countP Q`. -/
private theorem list_countP_le_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (P : α → Bool) (Q : β → Bool) (f : α → β)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hmem : ∀ x ∈ l1, P x = true → f x ∈ l2 ∧ Q (f x) = true)
    (hinj : ∀ x1 ∈ l1, ∀ x2 ∈ l1, P x1 = true → P x2 = true → f x1 = f x2 → x1 = x2) :
    l1.countP P ≤ l2.countP Q := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have hnd1' := List.nodup_cons.mp hnd1
    cases hPa : P a
    · simp only [List.countP_cons, hPa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih l2 hnd1'.2 hnd2
        (fun x hx hPx => hmem x (List.mem_cons_of_mem _ hx) hPx)
        (fun x1 hx1 x2 hx2 h1 h2 heq =>
          hinj x1 (List.mem_cons_of_mem _ hx1) x2 (List.mem_cons_of_mem _ hx2) h1 h2 heq)
    · have ⟨hfa_mem, hQfa⟩ := hmem a (List.mem_cons_self _ _) hPa
      have herase := list_countP_erase l2 Q (f a) hfa_mem hnd2 hQfa
      have ih' := ih (l2.erase (f a)) hnd1'.2 (list_nodup_erase hnd2 (f a))
        (fun x hx hPx => by
          have ⟨hfx_mem, hQfx⟩ := hmem x (List.mem_cons_of_mem _ hx) hPx
          have hne : f x ≠ f a := fun heq => by
            have hxa := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self _ _) hPx hPa heq
            exact hnd1'.1 (hxa ▸ hx)
          exact ⟨list_mem_erase_of_ne hfx_mem hne, hQfx⟩)
        (fun x1 hx1 x2 hx2 h1 h2 heq =>
          hinj x1 (List.mem_cons_of_mem _ hx1) x2 (List.mem_cons_of_mem _ hx2) h1 h2 heq)
      simp only [List.countP_cons, hPa, ↓reduceIte]
      omega

/-- Finite-set injection inequality: if `f : Fin n → Fin m` is injective on `P`
    and maps every `P`-true element into `Q`-true, then `countFin P ≤ countFin Q`. -/
theorem countFin_le_of_inj {n m : Nat} {P : Fin n → Bool} {Q : Fin m → Bool}
    (f : Fin n → Fin m)
    (hQ : ∀ x, P x = true → Q (f x) = true)
    (hinj : ∀ x1 x2, P x1 = true → P x2 = true → f x1 = f x2 → x1 = x2) :
    countFin P ≤ countFin Q := by
  unfold countFin
  exact list_countP_le_of_inj (List.finRange n) (List.finRange m) P Q f
    (nodup_finRange_self n) (nodup_finRange_self m)
    (fun x _ hPx => ⟨mem_finRange_self (f x), hQ x hPx⟩)
    (fun x1 _ x2 _ h1 h2 heq => hinj x1 x2 h1 h2 heq)

/-- Disjoint union of two predicates on `Fin n` sums their counts. -/
theorem countFin_disjoint_add {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ x, P x = true → Q x = false) :
    countFin (fun x => P x || Q x) = countFin P + countFin Q := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)),
      l.countP (fun x => P x || Q x) = l.countP P + l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a
      · cases hQa : Q a <;> simp [List.countP_cons, hPa, hQa] <;> omega
      · have hQa := hdisj a hPa
        simp [List.countP_cons, hPa, hQa]
        omega
  exact hgen (List.finRange n)

/-- Product-list injection: if each `x : Fin n` with `P x = true` has `m` distinct witnesses
    `g x b : Fin k` (for all `b : Fin m`) satisfying `Q (g x b) = true` and `g` is globally
    injective on `(x, b)` for `P x = true`, then `countFin P * m ≤ countFin Q`. -/


private theorem list_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hxt, hfx⟩
    exact hnd'.1 (hinj x a hfx ▸ hxt)

private theorem list_nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a t ih =>
    have h1' := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, ih h1'.2 (fun x hx b hb => hdisj x (List.mem_cons_of_mem _ hx) b hb)⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl ht => exact h1'.1 ht
    | inr h2m => exact hdisj a (List.mem_cons_self _ _) a h2m rfl

theorem countFin_mul_le_of_prod_inj {n m k : Nat}
    {P : Fin n → Bool} {Q : Fin k → Bool}
    (g : Fin n → Fin m → Fin k)
    (hQ : ∀ x b, P x = true → Q (g x b) = true)
    (hinj : ∀ x1 b1 x2 b2, P x1 = true → P x2 = true → g x1 b1 = g x2 b2 → x1 = x2 ∧ b1 = b2) :
    countFin P * m ≤ countFin Q := by
  -- Flatten `Fin n × Fin m` via `List.finRange n` and `List.finRange m`
  let prodList : List (Fin n × Fin m) :=
    (List.finRange n).flatMap (fun x => (List.finRange m).map (fun b => (x, b)))
  have hndProd : prodList.Nodup := by
    have hgen : ∀ (l : List (Fin n)), l.Nodup →
        (l.flatMap (fun x => (List.finRange m).map (fun b => (x, b)))).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a t ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]
        refine list_nodup_append ?_ (ih hnd'.2) ?_
        · exact list_nodup_map (fun b1 b2 h => (Prod.mk.inj h).2) (nodup_finRange_self m)
        · intro p hp1 p2 hp2 heq
          subst heq
          rcases List.mem_map.mp hp1 with ⟨b1, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨x2, hx2, hpm⟩
          rcases List.mem_map.mp hpm with ⟨b2, _, hpair⟩
          have hax := (Prod.mk.inj hpair).1
          exact hnd'.1 (hax ▸ hx2)
    exact hgen (List.finRange n) (nodup_finRange_self n)
  have hcountProd : prodList.countP (fun p => P p.1) = countFin P * m := by
    unfold countFin
    have hgen : ∀ (l : List (Fin n)),
        (l.flatMap (fun x => (List.finRange m).map (fun b => (x, b)))).countP (fun p => P p.1) =
          l.countP P * m := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
        have hrow : ((List.finRange m).map (fun b => (a, b))).countP (fun p => P p.1) =
            if P a = true then m else 0 := by
          cases hPa : P a
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hz : ∀ (lb : List (Fin m)),
                (lb.map (fun b => (a, b))).countP (fun p => P p.1) = 0 := by
              intro lb; induction lb with
              | nil => simp
              | cons _ _ ihb => simp [List.countP_cons, hPa, ihb]
            exact hz (List.finRange m)
          · simp only [↓reduceIte]
            have hm : ∀ (lb : List (Fin m)),
                (lb.map (fun b => (a, b))).countP (fun p => P p.1) = lb.length := by
              intro lb; induction lb with
              | nil => simp
              | cons _ _ ihb => simp [List.countP_cons, hPa, ihb]
            rw [hm (List.finRange m), List.length_finRange]
        rw [hrow]
        cases hPa : P a <;> simp [Nat.add_mul, Nat.add_comm]
    exact hgen (List.finRange n)
  rw [← hcountProd]
  unfold countFin
  exact list_countP_le_of_inj prodList (List.finRange k)
    (fun p => P p.1) Q (fun p => g p.1 p.2)
    hndProd (nodup_finRange_self k)
    (fun p _ hP => ⟨mem_finRange_self (g p.1 p.2), hQ p.1 p.2 hP⟩)
    (fun p1 _ p2 _ h1 h2 heq => by
      have ⟨hx, hb⟩ := hinj p1.1 p1.2 p2.1 p2.2 h1 h2 heq
      cases p1; cases p2; dsimp at hx hb; rw [hx, hb])

/-! ## Section 2: Permanent Stop Budget & §5 Stabilized State -/

/-- A permanent stop configuration: a subset of clients `stopped : Fin cfg.B → Bool`
    of size at most `cfg.f`. -/
structure StopBudget (cfg : ProtoConfig) where
  stopped : Fin cfg.B → Bool
  budget  : countFin stopped ≤ cfg.f

/-- Helper predicate: client `c : Fin cfg.B` is designated iff `c.val < cfg.d`. -/
def isDesignated (cfg : ProtoConfig) (c : Fin cfg.B) : Bool :=
  decide (c.val < cfg.d)

/-- Count of designated clients is `cfg.d`. -/
theorem countFin_isDesignated (cfg : ProtoConfig) :
    countFin (isDesignated cfg) = cfg.d := by
  unfold countFin isDesignated
  have hgen : ∀ (k : Nat) (hk : k ≤ cfg.B),
      ((List.finRange cfg.B).filter (fun c => decide (c.val < k))).length = k := by
    intro k hk
    induction k with
    | zero =>
      have : (List.finRange cfg.B).filter (fun c => decide (c.val < 0)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro c _; simp
      rw [this]; simp
    | succ k ih =>
      have hk' : k ≤ cfg.B := Nat.le_of_succ_le hk
      have ih' := ih hk'
      -- Count elements `< k + 1` equals count `< k` plus 1 (the unique element `⟨k, hk⟩`)
      have hcount : ∀ (l : List (Fin cfg.B)),
          l.Nodup → (⟨k, hk⟩ : Fin cfg.B) ∈ l →
          l.countP (fun c => decide (c.val < k + 1)) =
            l.countP (fun c => decide (c.val < k)) + 1 := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons a t iht =>
          have hnd' := List.nodup_cons.mp hnd
          cases List.mem_cons.mp hmem with
          | inl heq =>
            subst heq
            have htail : t.countP (fun c => decide (c.val < k + 1)) =
                t.countP (fun c => decide (c.val < k)) := by
              have hnotmem_t : (⟨k, hk⟩ : Fin cfg.B) ∉ t := hnd'.1
              clear iht hmem hnd hnd'
              induction t with
              | nil => simp
              | cons b bs ihb =>
                have hne : b ≠ ⟨k, hk⟩ := fun h => hnotmem_t (h ▸ List.mem_cons_self _ _)
                have hval : b.val ≠ k := fun h => hne (Fin.ext h)
                have heq_b : decide (b.val < k + 1) = decide (b.val < k) := by
                  by_cases hlt : b.val < k
                  · have hlt2 : b.val < k + 1 := Nat.lt_succ_of_lt hlt
                    simp [hlt, hlt2]
                  · have hgt : ¬ (b.val < k + 1) := by omega
                    simp [hlt, hgt]
                simp only [List.countP_cons, heq_b]
                rw [ihb (fun hm => hnotmem_t (List.mem_cons_of_mem _ hm))]
            simp only [List.countP_cons, Nat.lt_succ_self, decide_true, ↓reduceIte,
                       Nat.lt_irrefl, decide_false, Bool.false_eq_true, Nat.add_zero]
            omega
          | inr hmt =>
            have hne : a ≠ ⟨k, hk⟩ := fun h => hnd'.1 (h ▸ hmt)
            have hval : a.val ≠ k := fun h => hne (Fin.ext h)
            have heq_a : decide (a.val < k + 1) = decide (a.val < k) := by
              by_cases hlt : a.val < k
              · have hlt2 : a.val < k + 1 := Nat.lt_succ_of_lt hlt
                simp [hlt, hlt2]
              · have hgt : ¬ (a.val < k + 1) := by omega
                simp [hlt, hgt]
            simp only [List.countP_cons, heq_a]
            have ih'' := iht hnd'.2 hmt
            omega
      rw [← List.countP_eq_length_filter] at ih' ⊢
      rw [hcount (List.finRange cfg.B) (nodup_finRange_self cfg.B) (mem_finRange_self ⟨k, hk⟩)]
      omega
  rw [List.countP_eq_length_filter]
  exact hgen cfg.d cfg.hd

/-- Whether lease record `t` currently holds a physical slot or directory obligation
    (`PIN`, manual `BUSY`, or pending `OFFER`). -/
def hasPhysHold {cfg : ProtoConfig} (s : ProtoState cfg) (t : Fin cfg.P) : Bool :=
  match s.A t with
  | .pin _ => true
  | _ => s.heldDir t |>.isSome

/-- Whether lease record `t` currently publishes a nonroot tag identity `h ≠ s.root q`
    (for root `q`). -/
def holdsNonrootTag {cfg : ProtoConfig} (s : ProtoState cfg) (q : Fin cfg.R)
    (t : Fin cfg.P) : Bool :=
  match s.A t with
  | .keep h   => decide (h ≠ s.root q)
  | .prep h   => decide (h ≠ s.root q)
  | .staged h => decide (h ≠ s.root q)
  | .armed h  => decide (h ≠ s.root q)
  | _ => false

/--
  **§5 Stabilized State under `sb : StopBudget cfg`**:
  Captures the state reached after active (non-stopped) clients finish or help-clear all
  transient states (`PREP`, `STAGED`, `CANCELED`, active `OFFER`s, and non-stopped pins/holds).
  Every field corresponds directly to an entry in the §5 permanent charge table:
  - `owner_unique`: each client owns at most one active lease record (exclusive lease ownership).
  - `no_pending_offers`: all `OFFER` entries have been settled by helpers (`D[i] ≠ OFFER`).
  - `no_cancelable`: no record remains in cancelable `PREP`/`STAGED`/`CANCELED` states.
  - `phys_only_stopped`: only permanently stopped clients retain physical holds (`PIN` or `BUSY`).
  - `tag_only_stopped`: only permanently stopped clients retain nonroot tag identities.
  - `nondes_no_double_charge`: a nondesignated client (`c.val ≥ d`) cannot simultaneously
    retain both a physical hold (`hasPhysHold`) AND a nonroot tag identity (`holdsNonrootTag`),
    matching §5: unresolved offers carry `(≤ 1 phys, 0 nonroot tag)` while resolved offers
    carry `(0 phys, ≤ 1 nonroot tag)`.
-/
structure StabilizedState (cfg : ProtoConfig) (sb : StopBudget cfg)
    (q : Fin cfg.R) (s : ProtoState cfg) : Prop where
  owner_unique :
    ∀ t1 t2 c, s.owner t1 = some c → s.owner t2 = some c → t1 = t2
  no_pending_offers :
    ∀ i t l, s.D i ≠ .offer t l
  no_cancelable :
    ∀ t h, s.A t ≠ .prep h ∧ s.A t ≠ .staged h ∧ s.A t ≠ .canceled
  phys_only_stopped :
    ∀ t, hasPhysHold s t = true → ∃ c, s.owner t = some c ∧ sb.stopped c = true
  tag_only_stopped :
    ∀ t, holdsNonrootTag s q t = true → ∃ c, s.owner t = some c ∧ sb.stopped c = true
  nondes_no_double_charge :
    ∀ t c, s.owner t = some c → cfg.d ≤ c.val →
      hasPhysHold s t = true → holdsNonrootTag s q t = false
  pred_settled :
    predecessorSettled s q

/-! ## Section 3: §5 Permanent Charge Accounting & Clean Free Slot Theorem -/

/-- Directory entry `i` is physically blocked if `D[i] = BUSY`, `D[i] = OFFER`,
    or `D[i] = FREE(j)` with some reader `A[t] = PIN(j)`. -/
def dirPhysBlocked {cfg : ProtoConfig} (s : ProtoState cfg) (i : Fin cfg.S) : Bool :=
  match s.D i with
  | .free j => (List.finRange cfg.P).any (fun t => decide (s.A t = .pin j))
  | .busy => true
  | .offer _ _ => true

/-- Whether `s.A t` carries a writer tag identity equal to `cand`. -/
def matchesPair {cfg : ProtoConfig} (s : ProtoState cfg) (t : Fin cfg.P)
    (cand : RootPair cfg) : Bool :=
  match s.A t with
  | .keep h   => decide (h = cand)
  | .prep h   => decide (h = cand)
  | .staged h => decide (h = cand)
  | .armed h  => decide (h = cand)
  | _ => false

def dirTagExhausted {cfg : ProtoConfig} (s : ProtoState cfg) (q : Fin cfg.R)
    (i : Fin cfg.S) : Bool :=
  match s.D i with
  | .free j =>
      !(dirPhysBlocked s i) &&
      (List.finRange cfg.T).all (fun b =>
        (List.finRange cfg.P).any (fun t =>
          holdsNonrootTag s q t && matchesPair s t (j, b)))
  | _ => false

/-- Exact relation: if `dirPhysBlocked s i = false` and `dirTagExhausted s q i = false`,
    then `s.D i = .free j` for an unpinned `j` and some clean tag `b` with `isCleanFor s q (j, b)`. -/
theorem clean_slot_of_not_blocked_not_exhausted {cfg : ProtoConfig}
    {s : ProtoState cfg} (inv : JointInv cfg s) (q : Fin cfg.R) (i : Fin cfg.S)
    (hnp : dirPhysBlocked s i = false)
    (hne : dirTagExhausted s q i = false) :
    ∃ (j : Fin cfg.M) (b : Fin cfg.T),
      s.D i = .free j ∧ s.owed i = some j ∧
      (∀ u : Fin cfg.P, s.A u ≠ .pin j) ∧
      isCleanFor s q (j, b) := by
  cases hDi : s.D i with
  | busy =>
    simp [dirPhysBlocked, hDi] at hnp
  | offer t l =>
    simp [dirPhysBlocked, hDi] at hnp
  | free j =>
    have hOwed : s.owed i = some j := inv.dir_free_owed i j hDi
    have hUnpin : ∀ u : Fin cfg.P, s.A u ≠ .pin j := by
      intro u hpu
      have htrue : dirPhysBlocked s i = true := by
        simp only [dirPhysBlocked, hDi, List.any_eq_true]
        exact ⟨u, mem_finRange_self u, decide_eq_true hpu⟩
      rw [htrue] at hnp; cases hnp
    -- From `hne`, there exists `b : Fin cfg.T` not matched by any `holdsNonrootTag` record
    simp only [dirTagExhausted, hDi, hnp, Bool.not_false, Bool.true_and] at hne
    have hex_b : ∃ b : Fin cfg.T,
        ((List.finRange cfg.P).any (fun t =>
          holdsNonrootTag s q t && matchesPair s t (j, b))) = false := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ b ∈ List.finRange cfg.T,
          ((List.finRange cfg.P).any (fun t =>
            holdsNonrootTag s q t && matchesPair s t (j, b))) = true := by
        intro b _
        cases hval : ((List.finRange cfg.P).any (fun t =>
            holdsNonrootTag s q t && matchesPair s t (j, b))) with
        | true => rfl
        | false => exact absurd ⟨b, hval⟩ hno
      have htrue := List.all_eq_true.mpr hall
      rw [htrue] at hne; cases hne
    rcases hex_b with ⟨b, hb⟩
    refine ⟨j, b, rfl, hOwed, hUnpin, ?_⟩
    intro ⟨t, hdis⟩
    have ht_false : (holdsNonrootTag s q t && matchesPair s t (j, b)) = false := by
      cases hv : (holdsNonrootTag s q t && matchesPair s t (j, b)) with
      | false => rfl
      | true =>
        have hany : ((List.finRange cfg.P).any (fun t =>
            holdsNonrootTag s q t && matchesPair s t (j, b))) = true :=
          List.any_eq_true.mpr ⟨t, mem_finRange_self t, hv⟩
        rw [hany] at hb; cases hb
    cases hAt : s.A t with
    | none => simp [isDisplacedExpected, hAt] at hdis
    | pin _ => simp [isDisplacedExpected, hAt] at hdis
    | canceled => simp [isDisplacedExpected, hAt] at hdis
    | keep h =>
      simp only [isDisplacedExpected, hAt] at hdis
      simp only [holdsNonrootTag, matchesPair, hAt, decide_eq_true hdis.2, decide_eq_true hdis.1,
                 Bool.and_self] at ht_false
      cases ht_false
    | prep h =>
      simp only [isDisplacedExpected, hAt] at hdis
      simp only [holdsNonrootTag, matchesPair, hAt, decide_eq_true hdis.2, decide_eq_true hdis.1,
                 Bool.and_self] at ht_false
      cases ht_false
    | staged h =>
      simp only [isDisplacedExpected, hAt] at hdis
      simp only [holdsNonrootTag, matchesPair, hAt, decide_eq_true hdis.2, decide_eq_true hdis.1,
                 Bool.and_self] at ht_false
      cases ht_false
    | armed h =>
      simp only [isDisplacedExpected, hAt] at hdis
      simp only [holdsNonrootTag, matchesPair, hAt, decide_eq_true hdis.2, decide_eq_true hdis.1,
                 Bool.and_self] at ht_false
      cases ht_false

/-- Auxiliary reachable invariant: a lease record `t` holding a reader `PIN(x)` never
    simultaneously owns a directory entry (`heldDir t = none`). -/
theorem reachable_pin_no_heldDir {cfg : ProtoConfig} {s : ProtoState cfg}
    (hreach : Reachable cfg s) :
    ∀ (t : Fin cfg.P) (x : Fin cfg.M), s.A t = .pin x → s.heldDir t = none := by
  induction hreach with
  | init => intro t x h; cases h
  | step _ hstep ih =>
    intro t' x' hpin
    cases hstep with
    | @readerPin t q c _ _ _ hNoDir =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; exact hNoDir
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @readerUnpin t x _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @acquireManual t i j c _ hAnone _ _ _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [hAnone] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht]; exact ih t' x' hpin
    | @releaseManual t i j _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; exact upd_self _ _ _
      · rw [upd_ne _ _ _ _ ht]; exact ih t' x' hpin
    | @desBeginKeep t q c j i _ _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @desCommitDirect t q i j b h _ _ _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; rw [upd_ne _ _ _ _ ht]; exact ih t' x' hpin
    | @desAbortKeep t h _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @offerPrep t q c j i _ _ _ _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @offerStage t q h j i _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @offerArm t i l j h _ _ _ _ _ _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @offerCancelEarly t h _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | @helperSettle u t i l x _ _ _ _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; exact upd_self _ _ _
      · rw [upd_ne _ _ _ _ ht]; exact ih t' x' hpin
    | @offerIssuerFinish t _ =>
      dsimp only at *
      by_cases ht : t' = t
      · subst ht; rw [upd_self] at hpin; cases hpin
      · rw [upd_ne _ _ _ _ ht] at hpin; exact ih t' x' hpin
    | acquireLease _ _ => exact ih t' x' hpin
    | releaseLease _ _ _ _ _ _ => exact ih t' x' hpin
    | desStartCopy _ _ _ => exact ih t' x' hpin
    | helperAdopt _ => exact ih t' x' hpin
    | offerCommitRoot _ _ _ _ _ _ _ _ _ _ => exact ih t' x' hpin
    | helperClear => exact ih t' x' hpin

/--
  **§5 Main Progress Charge Theorem (`exists_clean_free_slot`)**:
  In any reachable stabilized state `s` under `≤ f` permanent stops, there exists a
  directory entry `i : Fin cfg.S`, slot `j : Fin cfg.M`, and tag `b : Fin cfg.T` such that
  `D[i] = FREE(j)`, `j` is unpinned, and `(j, b)` is clean for root `q`.
-/
theorem exists_clean_free_slot {cfg : ProtoConfig} {sb : StopBudget cfg}
    {q : Fin cfg.R} {s : ProtoState cfg}
    (hreach : Reachable cfg s) (hstab : StabilizedState cfg sb q s) :
    ∃ (i : Fin cfg.S) (j : Fin cfg.M) (b : Fin cfg.T),
      s.D i = .free j ∧ s.owed i = some j ∧
      (∀ u : Fin cfg.P, s.A u ≠ .pin j) ∧
      isCleanFor s q (j, b) := by
  have inv := reachable_jointInv hreach
  -- Define stopped client subsets for charge accounting:
  -- `stoppedPhys c`: stopped client `c` owns a record with `hasPhysHold = true`
  -- `stoppedNondesTag c`: stopped nondesignated client `c` owns a record with `holdsNonrootTag = true`
  -- `stoppedDes c`: stopped designated client `c`
  let stoppedPhys : Fin cfg.B → Bool := fun c =>
    sb.stopped c && (List.finRange cfg.P).any (fun t =>
      decide (s.owner t = some c) && hasPhysHold s t)
  let stoppedNondesTag : Fin cfg.B → Bool := fun c =>
    sb.stopped c && !(isDesignated cfg c) && (List.finRange cfg.P).any (fun t =>
      decide (s.owner t = some c) && holdsNonrootTag s q t)
  let stoppedDes : Fin cfg.B → Bool := fun c =>
    sb.stopped c && isDesignated cfg c
  let u : Nat := countFin stoppedNondesTag
  -- Fact 1: `stoppedPhys` and `stoppedNondesTag` are disjoint (by `nondes_no_double_charge`)
  have hdisj_pn : ∀ c, stoppedPhys c = true → stoppedNondesTag c = false := by
    intro c hcp
    simp only [stoppedPhys, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcp
    rcases hcp with ⟨_, t1, _, hown1, hph1⟩
    cases hnt : stoppedNondesTag c with
    | false => rfl
    | true =>
      simp only [stoppedNondesTag, Bool.and_eq_true, Bool.not_eq_true',
                 List.any_eq_true, decide_eq_true_eq] at hnt
      rcases hnt with ⟨⟨_, hnd⟩, t2, _, hown2, htg2⟩
      have ht_eq : t1 = t2 := hstab.owner_unique t1 t2 c hown1 hown2
      subst ht_eq
      have hge : cfg.d ≤ c.val := by
        simp only [isDesignated, decide_eq_false_iff_not, Nat.not_lt] at hnd; exact hnd
      have hfls := hstab.nondes_no_double_charge t1 c hown1 hge hph1
      rw [hfls] at htg2; cases htg2
  -- Fact 2: `countFin stoppedPhys + u ≤ cfg.f` (both are subsets of `sb.stopped`)
  have hsum_le_f : countFin stoppedPhys + u ≤ cfg.f := by
    have hdisj_eq := countFin_disjoint_add stoppedPhys stoppedNondesTag hdisj_pn
    have hsub : countFin (fun c => stoppedPhys c || stoppedNondesTag c) ≤ countFin sb.stopped := by
      apply countFin_mono
      intro c hc
      simp only [Bool.or_eq_true] at hc
      cases hc with
      | inl h => simp only [stoppedPhys, Bool.and_eq_true] at h; exact h.1
      | inr h => simp only [stoppedNondesTag, Bool.and_eq_true] at h; exact h.1.1
    have hf := sb.budget
    omega
  have hu_le_f : u ≤ cfg.f := by omega
  have hphys_le : countFin stoppedPhys ≤ cfg.f - u := by omega
  -- Fact 3: `countFin stoppedDes ≤ min cfg.d cfg.f`
  have hdes_le_min : countFin stoppedDes ≤ min cfg.d cfg.f := by
    have h1 : countFin stoppedDes ≤ cfg.d := by
      rw [← countFin_isDesignated cfg]
      apply countFin_mono
      intro c hc; simp only [stoppedDes, Bool.and_eq_true] at hc; exact hc.2
    have h2 : countFin stoppedDes ≤ cfg.f := by
      calc countFin stoppedDes ≤ countFin sb.stopped := by
            apply countFin_mono
            intro c hc; simp only [stoppedDes, Bool.and_eq_true] at hc; exact hc.1
        _ ≤ cfg.f := sb.budget
    exact Nat.le_min.mpr ⟨h1, h2⟩
  -- Fact 4: `countFin dirPhysBlocked ≤ countFin stoppedPhys`
  -- Construct an injection `dirPhysBlocked → stoppedPhys` via `Classical.choose`
  have hdir_phys_le : countFin (dirPhysBlocked s) ≤ countFin stoppedPhys := by
    have hmap : ∀ i : Fin cfg.S, dirPhysBlocked s i = true →
        ∃ (t : Fin cfg.P) (c : Fin cfg.B),
          s.owner t = some c ∧ stoppedPhys c = true ∧
          ((s.D i = .busy ∧ s.heldDir t = some i) ∨
           (∃ j, s.D i = .free j ∧ s.A t = .pin j)) := by
      intro i hpb
      cases hDi : s.D i with
      | offer t l => exact absurd hDi (hstab.no_pending_offers i t l)
      | busy =>
        rcases inv.dir_busy_owner i hDi with ⟨t, hdir_t, _⟩
        have hph : hasPhysHold s t = true := by
          unfold hasPhysHold
          cases hAt : s.A t with
          | pin _ => rfl
          | _ => simp [hdir_t]
        rcases hstab.phys_only_stopped t hph with ⟨c, hown, hst⟩
        have hcp : stoppedPhys c = true := by
          simp only [stoppedPhys, hst, Bool.true_and, List.any_eq_true]
          exact ⟨t, mem_finRange_self t, by simp [hown, hph]⟩
        exact ⟨t, c, hown, hcp, Or.inl ⟨rfl, hdir_t⟩⟩
      | free j =>
        simp only [dirPhysBlocked, hDi, List.any_eq_true, decide_eq_true_eq] at hpb
        rcases hpb with ⟨t, _, hpin⟩
        have hph : hasPhysHold s t = true := by simp [hasPhysHold, hpin]
        rcases hstab.phys_only_stopped t hph with ⟨c, hown, hst⟩
        have hcp : stoppedPhys c = true := by
          simp only [stoppedPhys, hst, Bool.true_and, List.any_eq_true]
          exact ⟨t, mem_finRange_self t, by simp [hown, hph]⟩
        exact ⟨t, c, hown, hcp, Or.inr ⟨j, rfl, hpin⟩⟩
    have hB_pos : 0 < cfg.B := by have := cfg.hB; omega
    let c0 : Fin cfg.B := ⟨0, hB_pos⟩
    let f : Fin cfg.S → Fin cfg.B := fun i =>
      if h : dirPhysBlocked s i = true then (Classical.choose (Classical.choose_spec (hmap i h)))
      else c0
    apply countFin_le_of_inj f
    · intro i hi
      simp only [f, dif_pos hi]
      exact (Classical.choose_spec (Classical.choose_spec (hmap i hi))).2.1
    · intro i1 i2 h1 h2 heq
      simp only [f, dif_pos h1, dif_pos h2] at heq
      let t1 : Fin cfg.P := Classical.choose (hmap i1 h1)
      let c1 : Fin cfg.B := Classical.choose (Classical.choose_spec (hmap i1 h1))
      have hc1 : s.owner t1 = some c1 ∧ stoppedPhys c1 = true ∧
          ((s.D i1 = .busy ∧ s.heldDir t1 = some i1) ∨
           (∃ j, s.D i1 = .free j ∧ s.A t1 = .pin j)) :=
        Classical.choose_spec (Classical.choose_spec (hmap i1 h1))
      let t2 : Fin cfg.P := Classical.choose (hmap i2 h2)
      let c2 : Fin cfg.B := Classical.choose (Classical.choose_spec (hmap i2 h2))
      have hc2 : s.owner t2 = some c2 ∧ stoppedPhys c2 = true ∧
          ((s.D i2 = .busy ∧ s.heldDir t2 = some i2) ∨
           (∃ j, s.D i2 = .free j ∧ s.A t2 = .pin j)) :=
        Classical.choose_spec (Classical.choose_spec (hmap i2 h2))
      have hceq : c1 = c2 := heq
      have hteq : t1 = t2 := hstab.owner_unique t1 t2 c1 hc1.1 (hceq ▸ hc2.1)
      rw [← hteq] at hc2
      cases hc1.2.2 with
      | inl hb1 =>
        cases hc2.2.2 with
        | inl hb2 =>
          rw [hb1.2] at hb2; cases hb2.2; rfl
        | inr hp2 =>
          rcases hp2 with ⟨j2, _, hpin2⟩
          have hnone := reachable_pin_no_heldDir hreach t1 j2 hpin2
          rw [hnone] at hb1; cases hb1.2
      | inr hp1 =>
        rcases hp1 with ⟨j1, hD1, hpin1⟩
        cases hc2.2.2 with
        | inl hb2 =>
          have hnone := reachable_pin_no_heldDir hreach t1 j1 hpin1
          rw [hnone] at hb2; cases hb2.2
        | inr hp2 =>
          rcases hp2 with ⟨j2, hD2, hpin2⟩
          rw [hpin1] at hpin2; cases hpin2
          exact inv.owed_distinct i1 i2 j1 (inv.dir_free_owed i1 j1 hD1) (inv.dir_free_owed i2 j1 hD2)
  -- Fact 5: `countFin (dirTagExhausted s q) * cfg.T ≤ countFin stoppedDes + u`
  have hdir_tag_mul : countFin (dirTagExhausted s q) * cfg.T ≤ countFin stoppedDes + u := by
    let tagOwner : Fin cfg.B → Bool := fun c => stoppedDes c || stoppedNondesTag c
    have htagOwner_le : countFin tagOwner ≤ countFin stoppedDes + u :=
      countFin_union_le stoppedDes stoppedNondesTag
    -- Every `(i, b)` with `dirTagExhausted s q i = true` has a unique witness `t` (hence unique `c`)
    have hwit : ∀ (i : Fin cfg.S) (b : Fin cfg.T), dirTagExhausted s q i = true →
        ∃ (t : Fin cfg.P) (c : Fin cfg.B) (j : Fin cfg.M),
          s.D i = .free j ∧ s.owner t = some c ∧ tagOwner c = true ∧
          (match s.A t with
           | .keep h | .prep h | .staged h | .armed h => h = (j, b)
           | _ => False) := by
      intro i b hex
      cases hDi : s.D i with
      | busy => simp [dirTagExhausted, hDi] at hex
      | offer _ _ => simp [dirTagExhausted, hDi] at hex
      | free j =>
        simp only [dirTagExhausted, hDi, Bool.and_eq_true, List.all_eq_true] at hex
        have hb := hex.2 b (mem_finRange_self b)
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with ⟨t, _, hnt, hmatch⟩
        have hmatch' : match s.A t with
            | .keep h | .prep h | .staged h | .armed h => h = (j, b)
            | _ => False := by
          unfold matchesPair at hmatch
          cases hAt : s.A t <;> simp [hAt] at hmatch ⊢ <;> exact hmatch
        rcases hstab.tag_only_stopped t hnt with ⟨c, hown, hst⟩
        have hto : tagOwner c = true := by
          unfold tagOwner
          by_cases hdes : isDesignated cfg c = true
          · simp [stoppedDes, hst, hdes]
          · simp only [Bool.not_eq_true] at hdes
            have hsn : stoppedNondesTag c = true := by
              simp only [stoppedNondesTag, hst, hdes, Bool.not_false, Bool.true_and,
                         List.any_eq_true]
              exact ⟨t, mem_finRange_self t, by simp [hown, hnt]⟩
            simp [hsn]
        exact ⟨t, c, j, rfl, hown, hto, hmatch'⟩
    have hB_pos : 0 < cfg.B := by have := cfg.hB; omega
    let c0 : Fin cfg.B := ⟨0, hB_pos⟩
    let g : Fin cfg.S → Fin cfg.T → Fin cfg.B := fun i b =>
      if h : dirTagExhausted s q i = true then
        Classical.choose (Classical.choose_spec (hwit i b h))
      else c0
    have hmul : countFin (dirTagExhausted s q) * cfg.T ≤ countFin tagOwner := by
      apply countFin_mul_le_of_prod_inj g
      · intro i b hi
        simp only [g, dif_pos hi]
        exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit i b hi)))).2.2.1
      · intro i1 b1 i2 b2 h1 h2 heq
        simp only [g, dif_pos h1, dif_pos h2] at heq
        let t1 : Fin cfg.P := Classical.choose (hwit i1 b1 h1)
        let c1 : Fin cfg.B := Classical.choose (Classical.choose_spec (hwit i1 b1 h1))
        let j1 : Fin cfg.M := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit i1 b1 h1)))
        have hw1 : s.D i1 = .free j1 ∧ s.owner t1 = some c1 ∧ tagOwner c1 = true ∧
            (match s.A t1 with | .keep h | .prep h | .staged h | .armed h => h = (j1, b1) | _ => False) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit i1 b1 h1)))
        let t2 : Fin cfg.P := Classical.choose (hwit i2 b2 h2)
        let c2 : Fin cfg.B := Classical.choose (Classical.choose_spec (hwit i2 b2 h2))
        let j2 : Fin cfg.M := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit i2 b2 h2)))
        have hw2 : s.D i2 = .free j2 ∧ s.owner t2 = some c2 ∧ tagOwner c2 = true ∧
            (match s.A t2 with | .keep h | .prep h | .staged h | .armed h => h = (j2, b2) | _ => False) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit i2 b2 h2)))
        have hceq : c1 = c2 := heq
        have hteq : t1 = t2 := hstab.owner_unique t1 t2 c1 hw1.2.1 (hceq ▸ hw2.2.1)
        rw [← hteq] at hw2
        have hpair : (j1, b1) = (j2, b2) := by
          cases hAt : s.A t1 with
          | none => simp [hAt] at hw1
          | pin _ => simp [hAt] at hw1
          | canceled => simp [hAt] at hw1
          | keep h => simp [hAt] at hw1 hw2; exact hw1.2.2.2.symm.trans hw2.2.2.2
          | prep h => simp [hAt] at hw1 hw2; exact hw1.2.2.2.symm.trans hw2.2.2.2
          | staged h => simp [hAt] at hw1 hw2; exact hw1.2.2.2.symm.trans hw2.2.2.2
          | armed h => simp [hAt] at hw1 hw2; exact hw1.2.2.2.symm.trans hw2.2.2.2
        have hj : j1 = j2 := (Prod.mk.inj hpair).1
        have hb : b1 = b2 := (Prod.mk.inj hpair).2
        rw [← hj] at hw2
        have hi : i1 = i2 :=
          inv.owed_distinct i1 i2 j1 (inv.dir_free_owed i1 j1 hw1.1) (inv.dir_free_owed i2 j1 hw2.1)
        exact ⟨hi, hb⟩
    omega
  -- Fact 6: Divide by `cfg.T ≥ 1` and apply `progress_charge_strict_lt_spares`
  have hdir_tag_le : countFin (dirTagExhausted s q) ≤ (min cfg.d cfg.f + u) / cfg.T := by
    have hle1 : countFin (dirTagExhausted s q) * cfg.T ≤ min cfg.d cfg.f + u := by omega
    have hdiv := nat_div_le_div_right (c := cfg.T) hle1
    rw [Nat.mul_div_cancel _ cfg.hT] at hdiv
    exact hdiv
  have hbad_lt_S :
      countFin (fun i => dirPhysBlocked s i || dirTagExhausted s q i) < cfg.S := by
    have hunion := countFin_union_le (dirPhysBlocked s) (dirTagExhausted s q)
    have hstrict := progress_charge_strict_lt_spares (d := cfg.d) cfg.hT hu_le_f
    have hmin : cfg.d.min cfg.f = min cfg.d cfg.f := rfl
    rw [hmin] at hstrict
    change countFin (fun x => dirPhysBlocked s x || dirTagExhausted s q x) < spares cfg.f cfg.T cfg.d
    omega
  -- Fact 7: Pigeonhole on `Fin cfg.S` yields an entry that is neither blocked nor exhausted
  rcases exists_of_countFin_lt hbad_lt_S with ⟨i, hi⟩
  simp only [Bool.or_eq_false_iff] at hi
  rcases clean_slot_of_not_blocked_not_exhausted inv q i hi.1 hi.2 with ⟨j, b, hD, hO, hUnpin, hCl⟩
  exact ⟨i, j, b, hD, hO, hUnpin, hCl⟩

/-! ## Section 4: Constructive Commit Enablement from a Clean Free Slot -/

/-- A step `s → s'` is a **root commit step** for root `q` if `root[q]` advances via
    either `desCommitDirect` or `offerCommitRoot`. -/
def IsCommitEvent {cfg : ProtoConfig} (s : ProtoState cfg) (q : Fin cfg.R) : ProtoEvent cfg → Prop
  | .desCommitDirect _ q' _ _ _ => q' = q
  | .offerCommitRoot t _ _ _ => (s.desc t).q = q
  | _ => False

/-- Multi-step reflexive-transitive closure of `Step` that contains at least one commit event. -/
inductive StepsWithCommit (cfg : ProtoConfig) (q : Fin cfg.R) :
    ProtoState cfg → ProtoState cfg → Prop where
  | commit {s s' : ProtoState cfg} {e : ProtoEvent cfg} :
      Step cfg s e s' → IsCommitEvent s q e → StepsWithCommit cfg q s s'
  | step_left {s s1 s2 : ProtoState cfg} {e : ProtoEvent cfg} :
      Step cfg s e s1 → StepsWithCommit cfg q s1 s2 → StepsWithCommit cfg q s s2

/--
  **Designated Direct-Commit Enablement (§5 / Theorem 1)**:
  From any reachable stabilized state `s` where a live designated client `c` (`c.val < d`)
  owns a clean idle lease record `t`, there is a 3-step `Step` derivation
  (`acquireManual` → `desBeginKeep` → `desCommitDirect`) that commits a fresh update to root `q`.
-/
theorem clean_slot_enables_des_commit {cfg : ProtoConfig} {sb : StopBudget cfg}
    {q : Fin cfg.R} {s : ProtoState cfg}
    (hreach : Reachable cfg s) (hstab : StabilizedState cfg sb q s)
    {t : Fin cfg.P} {c : Fin cfg.B}
    (hown : s.owner t = some c) (hdes : c.val < cfg.d)
    (hAnone : s.A t = .none) (hNoSlot : s.heldSlot t = none)
    (hNoDir : s.heldDir t = none) (hNoCopy : s.copying t = none)
    (hSettled : s.offerSettled t = true) :
    ∃ s', StepsWithCommit cfg q s s' ∧ Reachable cfg s' := by
  rcases exists_clean_free_slot hreach hstab with ⟨i, j, b, hD, hOwed, hUnpin, hClean⟩
  -- Step 1: `acquireManual t i j`
  let s1 : ProtoState cfg :=
    { s with
      D := upd s.D i .busy
      owed := upd s.owed i none
      heldSlot := upd s.heldSlot t (some j)
      heldDir := upd s.heldDir t (some i) }
  have hstep1 : Step cfg s (.acquireManual t i j) s1 :=
    Step.acquireManual hown hAnone hNoSlot hNoDir hNoCopy hD hOwed hUnpin hSettled
  -- Step 2: `desBeginKeep t q`
  let s2 : ProtoState cfg :=
    { s1 with A := upd s1.A t (.keep (s1.root q)) }
  have hstep2 : Step cfg s1 (.desBeginKeep t q) s2 :=
    Step.desBeginKeep hown hdes hAnone (upd_self _ _ _) (upd_self _ _ _) (upd_self _ _ _)
  -- Step 3: `desCommitDirect t q i j b`
  have hClean2 : isCleanFor s2 q (j, b) := by
    intro ⟨t', hdis⟩
    by_cases ht' : t' = t
    · subst ht'
      dsimp only [isDisplacedExpected, s2, s1] at hdis
      rw [upd_self] at hdis
      exact hdis.2 rfl
    · dsimp only [isDisplacedExpected, s2, s1] at hdis
      rw [upd_ne _ _ _ _ ht'] at hdis
      exact hClean ⟨t', hdis⟩
  let s3 : ProtoState cfg :=
    { s2 with
      root := upd s2.root q (j, b)
      rootInstalledBy := upd s2.rootInstalledBy q none
      D := upd s2.D i (.free (s2.root q).1)
      owed := upd s2.owed i (some (s2.root q).1)
      A := upd s2.A t .none
      heldSlot := upd s2.heldSlot t none
      heldDir := upd s2.heldDir t none
      copying := upd s2.copying t none }
  have hstep3 : Step cfg s2 (.desCommitDirect t q i j b) s3 :=
    Step.desCommitDirect (upd_self _ _ _) (upd_self _ _ _) (upd_self _ _ _)
      (upd_self _ _ _) rfl hstab.pred_settled hClean2
  refine ⟨s3, ?_, ?_⟩
  · exact StepsWithCommit.step_left hstep1
      (StepsWithCommit.step_left hstep2
        (StepsWithCommit.commit hstep3 rfl))
  · exact Reachable.step (Reachable.step (Reachable.step hreach hstep1) hstep2) hstep3

/-! ## Section 5: Explicit Scheduling, System-Wide Liveness, and Endpoint Corollaries -/

/-- An infinite execution of the protocol. -/
def Exec (cfg : ProtoConfig) := Nat → ProtoState cfg

/-- A valid execution starts at `initState` and takes either a valid `Step` or a stutter step. -/
structure ValidExec (cfg : ProtoConfig) (E : Exec cfg) : Prop where
  init : E 0 = initState cfg
  step : ∀ k, E (k + 1) = E k ∨ ∃ e, Step cfg (E k) e (E (k + 1))

/-- Every state in a valid execution is `Reachable`. -/
theorem validExec_reachable {cfg : ProtoConfig} {E : Exec cfg}
    (hv : ValidExec cfg E) (k : Nat) : Reachable cfg (E k) := by
  induction k with
  | zero => rw [hv.init]; exact Reachable.init
  | succ k ih =>
    cases hv.step k with
    | inl hstut => rw [hstut]; exact ih
    | inr hst => rcases hst with ⟨_, hstep⟩; exact Reachable.step ih hstep

/-- A commit step occurs at index `k` in execution `E`. -/
def CommitAt {cfg : ProtoConfig} (E : Exec cfg) (q : Fin cfg.R) (k : Nat) : Prop :=
  ∃ e, Step cfg (E k) e (E (k + 1)) ∧ IsCommitEvent (E k) q e

/--
  **Explicit Fair Scheduling & Bounded-Cleanup Hypothesis (`FairService`)**:
  Models an adversary with at most `f` permanent stops (`sb : StopBudget cfg`) where:
  1. At every time `k0`, either a commit already
     occurs at some `k ≥ k0`, OR the execution reaches a stabilized state
     at some `k1 ≥ k0`.
  2. Whenever a stabilized state at `k1` has an available clean free slot `(i, j, b)`
     (guaranteed unconditionally by `exists_clean_free_slot`), the fair scheduler schedules
     a live client to consume a clean free slot and commit at some `k2 ≥ k1`.
  This makes the scheduling and fairness assumptions 100% explicit rather than hidden.
-/
structure FairService (cfg : ProtoConfig) (sb : StopBudget cfg)
    (q : Fin cfg.R) (E : Exec cfg) : Prop where
  reaches_stabilized_or_commits :
    ∀ k0, (∃ k, k0 ≤ k ∧ CommitAt E q k) ∨
          (∃ k1, k0 ≤ k1 ∧ StabilizedState cfg sb q (E k1))
  schedules_enabled_commit :
    ∀ k1, StabilizedState cfg sb q (E k1) →
      (∃ i j b, (E k1).D i = .free j ∧ (E k1).owed i = some j ∧
                (∀ u, (E k1).A u ≠ .pin j) ∧ isCleanFor (E k1) q (j, b)) →
      ∃ k2, k1 ≤ k2 ∧ CommitAt E q k2

/--
  **System-Wide Progress Theorem (`system_wide_progress`)**:
  In any valid execution `E` with `≤ f` permanent stops and explicit fair scheduling
  `FairService`, from every time `k0` there exists `k ≥ k0` at which a root commit succeeds.
-/
theorem system_wide_progress {cfg : ProtoConfig} {sb : StopBudget cfg}
    {q : Fin cfg.R} {E : Exec cfg}
    (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) (k0 : Nat) :
    ∃ k, k0 ≤ k ∧ CommitAt E q k := by
  cases hfair.reaches_stabilized_or_commits k0 with
  | inl hcom => exact hcom
  | inr hstab =>
    rcases hstab with ⟨k1, hk1, hst⟩
    have hreach := validExec_reachable hv k1
    have hslot := exists_clean_free_slot hreach hst
    rcases hfair.schedules_enabled_commit k1 hst hslot with ⟨k2, hk2, hcom⟩
    exact ⟨k2, Nat.le_trans hk1 hk2, hcom⟩

/--
  **Theorem 1 / §5 Retention Endpoint Corollary (`d ≥ f`)**:
  When `f ≤ d` (so `S = f + 1 + f / T` and `M = R + f + 1 + f / T`), every reachable
  stabilized state has a clean free slot and satisfies `system_wide_progress`.
-/
theorem retention_endpoint_progress {cfg : ProtoConfig} (hd : cfg.f ≤ cfg.d)
    {sb : StopBudget cfg} {q : Fin cfg.R} {E : Exec cfg}
    (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) (k0 : Nat) :
    cfg.M = cfg.R + cfg.f + 1 + cfg.f / cfg.T ∧
    ∃ k, k0 ≤ k ∧ CommitAt E q k := by
  refine ⟨?_, system_wide_progress hv hfair k0⟩
  rw [cfg.M_eq_capacity, capacity_retention_endpoint hd]

/--
  **Theorem 2 Release Endpoint Corollary (`d = 0`)**:
  When `d = 0` (so `S = f + 1` and `M = R + f + 1`, independent of `T ≥ 1`), every reachable
  stabilized state has a clean free slot and satisfies `system_wide_progress`.
-/
theorem release_endpoint_progress {cfg : ProtoConfig} (hd : cfg.d = 0)
    {sb : StopBudget cfg} {q : Fin cfg.R} {E : Exec cfg}
    (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) (k0 : Nat) :
    cfg.M = cfg.R + cfg.f + 1 ∧
    ∃ k, k0 ≤ k ∧ CommitAt E q k := by
  refine ⟨?_, system_wide_progress hv hfair k0⟩
  rw [cfg.M_eq_capacity, hd, capacity_release_endpoint]

end B2
