#!/usr/bin/env bash
set -euo pipefail

# B2 Stage 2C — Deterministic Weak-Memory Verification Script
# Preserves the Stage 2B all-SC baseline untouched.
# Runs:
#   1. Lean 4.15.0 clean build & axiom audit (WeakMemory)
#   2. Finite event-graph litmus solver (7 validation + 14 B2/combined pass checks)


SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"


mkdir -p evidence

echo "=== Toolchain Check ===" | tee evidence/build_2c.log
lean --version | tee -a evidence/build_2c.log
lake --version | tee -a evidence/build_2c.log
python3 --version | tee -a evidence/build_2c.log

echo "" | tee -a evidence/build_2c.log
echo "=== Lean 4 Stage 2C Clean Build (lake clean && lake build) ===" | tee -a evidence/build_2c.log
(cd lean && lake clean && lake build 2>&1) | tee -a evidence/build_2c.log

echo "" | tee -a evidence/build_2c.log
echo "=== Lean 4 Stage 2C Axiom Audit (WeakMemory/AxiomAudit.lean) ===" | tee -a evidence/build_2c.log
(cd lean && LEAN_PATH=.lake/build/lib lean WeakMemory/AxiomAudit.lean 2>&1) | tee evidence/axioms_2c.log

if grep -q "sorryAx" evidence/axioms_2c.log; then
  echo "FAIL: sorryAx detected in axioms_2c.log!" >&2
  exit 1
fi
if grep -E "depends on axioms:" evidence/axioms_2c.log | grep -vqE "^'.*' depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )+\]$"; then
  echo "FAIL: non-standard axiom detected in axioms_2c.log!" >&2
  exit 1
fi
test "$(grep -c "^'" evidence/axioms_2c.log)" -eq 14
echo "PASS: Checked 14 Lean dependency reports." | tee -a evidence/build_2c.log
if [[ ${LEAN_ONLY:-0} == 1 ]]; then exit 0; fi

echo "" | tee -a evidence/build_2c.log
echo "=== Finite event-graph Litmus Model Checker (Validation + B2 + combined pass) ===" | tee -a evidence/build_2c.log
python3 litmus/rc11_checker.py 2>&1 | tee evidence/litmus.log

echo "" | tee -a evidence/build_2c.log
echo "=== STAGE 2C VERIFICATION COMPLETE: ALL CHECKS PASSED ===" | tee -a evidence/build_2c.log
