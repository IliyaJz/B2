import B2

/-!
# B2 Stage 2B — Complete Axiom Audit

Running `lean B2/AxiomAudit.lean` (with `LEAN_PATH=.lake/build/lib`) prints the exact
axioms depended on by every main theorem across all three tiers. Every theorem must
depend ONLY on standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`)
and NEVER on `sorryAx` or any custom axiom.
-/

-- Tier A: Pure Arithmetic & Finite-Set Lemmas (B2.Arithmetic)
#print axioms B2.capacity_eq_roots_add_spares
#print axioms B2.capacity_retention_endpoint
#print axioms B2.capacity_release_endpoint
#print axioms B2.capacity_minimal_iff
#print axioms B2.progress_charge_bound
#print axioms B2.progress_charge_strict_lt_spares
#print axioms B2.adversary_stage_budget
#print axioms B2.roadmap_capacities

-- Tier B: Abstract-Interface Adversary Lower Bounds (B2.LowerBound)
#print axioms B2.basic_lower_bound
#print axioms B2.capacity_lower_bound
#print axioms B2.restricted_root_lower_bound

-- Tier C1: Guarded SC Protocol Safety & Earliest-Event Induction (B2.Safety)
#print axioms B2.helper_label_exists
#print axioms B2.jointInv_init
#print axioms B2.jointInv_step
#print axioms B2.reachable_jointInv
#print axioms B2.slot_conservation
#print axioms B2.helper_settlement_exact
#print axioms B2.detached_offer_cannot_commit
#print axioms B2.predecessor_settled_before_displacement
#print axioms B2.freshness_on_root_commit
#print axioms B2.payload_exclusion
#print axioms B2.no_bad_event_in_trace

-- Tier C2: Guarded SC Protocol Progress & Liveness (B2.Progress)
#print axioms B2.reachable_pin_no_heldDir
#print axioms B2.exists_clean_free_slot
#print axioms B2.clean_slot_enables_des_commit
#print axioms B2.system_wide_progress
#print axioms B2.retention_endpoint_progress
#print axioms B2.release_endpoint_progress

-- Unified Top-Level Theorems (B2)
#print axioms B2.issuer_only_SC_correctness
#print axioms B2.retention_endpoint_correctness
#print axioms B2.release_endpoint_correctness

-- Tier C3: Retention scan model (B2.RetentionConcrete)
#print axioms B2.retReachable_concreteInv
#print axioms B2.concrete_retention_payload_exclusion
#print axioms B2.concrete_retention_clean_target

-- Tier C4: Offer scan model (B2.OfferConcrete)
#print axioms B2.offReachable_concreteInv
#print axioms B2.concrete_offer_payload_exclusion
#print axioms B2.concrete_offer_clean_target
#print axioms B2.concrete_offer_label_fresh

-- Projected operational cuts and immediate CAS resumption
#print axioms B2.SoloCuts.no_restore
#print axioms B2.cuts_lower_bound
