import WeakMemory.Model
import WeakMemory.Projection

/-!
# B2 Stage 2C — Weak-Memory Top-Level Module
Re-exports a fragment of the C++20 consistency rules (`WeakMemory.Model`) and all Stage 2C proofs
(`WeakMemory.Projection`): §7.1 two-fence scans, §7.1 filtered predecessor settlement,
§7.2 genuine happens-before edges, §7.3 probe visibility under `FP_SC`,
§7.3 machine-checked stale-BUSY negative control, and Combined pass local lemmas and seqlock fence reasoning.
-/
