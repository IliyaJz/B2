import B2.Cuts
import B2.Arithmetic
import B2.LowerBound
import B2.Protocol
import B2.Safety
import B2.Progress
import B2.RetentionConcrete
import B2.OfferConcrete

/-!
# B2 Stage 2B — Top-Level Theorem Index (SC Protocol, SC Model)

Arithmetic proves the capacity identities. LowerBound proves the lower
bound assuming AdversaryInterface. Protocol, Safety and Progress use
a guarded abstract state machine, and progress assumes FairService.
RetentionConcrete and OfferConcrete establish properties of scans in
separate models. The hand proof in Section 5 connects the algorithms
to their safety and system-wide progress requirements.
-/

namespace B2

/--
  **Guarded SC machine under FairService**:
  For any valid `ProtoConfig` with `M = R + f + 1 + min(d, f) / T`:
  1. **(Capacity Formula)** `cfg.M = capacity cfg.R cfg.f cfg.T cfg.d`.
  2. **(Safety)** Every reachable state satisfies `JointInv` (slot conservation, exact
     helper settlement, predecessor settlement before displacement, freshness, and
     §5 payload exclusion).
  3. **(Progress)** Under any permanent stop budget `sb` (`≤ f` stops) and explicit
     `FairService` scheduling, every reachable stabilized state has a clean unpinned free
     slot and commits occur infinitely often (`∀ k0, ∃ k ≥ k0, CommitAt E q k`).
-/
theorem issuer_only_SC_correctness
    (cfg : ProtoConfig) (sb : StopBudget cfg) (q : Fin cfg.R)
    (E : Exec cfg) (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) :
    (cfg.M = capacity cfg.R cfg.f cfg.T cfg.d) ∧
    (∀ k, JointInv cfg (E k)) ∧
    (∀ k0, ∃ k, k0 ≤ k ∧ CommitAt E q k) := by
  refine ⟨cfg.M_eq_capacity, ?_, ?_⟩
  · intro k
    exact reachable_jointInv (validExec_reachable hv k)
  · intro k0
    exact system_wide_progress hv hfair k0

/--
  **Unified SC Protocol Theorem 1 (Target-Retention Endpoint, `d ≥ f`)**:
  Exact SC capacity is `R + f + 1 + f / T` (lower bound via `capacity_lower_bound`,
  matching safety + progress via `issuer_only_SC_correctness` and
  `retention_endpoint_progress`).
-/
theorem retention_endpoint_correctness
    (cfg : ProtoConfig) (hd : cfg.f ≤ cfg.d)
    (sb : StopBudget cfg) (q : Fin cfg.R)
    (E : Exec cfg) (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) :
    (cfg.M = cfg.R + cfg.f + 1 + cfg.f / cfg.T) ∧
    (∀ k, JointInv cfg (E k)) ∧
    (∀ k0, ∃ k, k0 ≤ k ∧ CommitAt E q k) := by
  refine ⟨?_, fun k => reachable_jointInv (validExec_reachable hv k),
          fun k0 => system_wide_progress hv hfair k0⟩
  rw [cfg.M_eq_capacity, capacity_retention_endpoint hd]

/--
  **Unified SC Protocol Theorem 2 (Target-Release Endpoint, `d = 0`)**:
  Exact SC capacity is `R + f + 1` for every `T ≥ 1` (lower bound via `basic_lower_bound` /
  `capacity_lower_bound`, matching safety + progress via `issuer_only_SC_correctness`
  and `release_endpoint_progress`).
-/
theorem release_endpoint_correctness
    (cfg : ProtoConfig) (hd : cfg.d = 0)
    (sb : StopBudget cfg) (q : Fin cfg.R)
    (E : Exec cfg) (hv : ValidExec cfg E) (hfair : FairService cfg sb q E) :
    (cfg.M = cfg.R + cfg.f + 1) ∧
    (∀ k, JointInv cfg (E k)) ∧
    (∀ k0, ∃ k, k0 ≤ k ∧ CommitAt E q k) := by
  refine ⟨?_, fun k => reachable_jointInv (validExec_reachable hv k),
          fun k0 => system_wide_progress hv hfair k0⟩
  rw [cfg.M_eq_capacity, hd, capacity_release_endpoint]

end B2
