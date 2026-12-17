#!/usr/bin/env bash
set -euo pipefail

# B2 Stage 2B — Deterministic Lean 4 Verification Script
# Toolchain: leanprover/lean4:v4.15.0 (zero external dependencies)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"


mkdir -p evidence
# Saved logs cover the archived run. A replay writes its own logs.
if [[ -f evidence/build.log && -f evidence/axioms.log ]]; then
  mkdir -p evidence/replay
  logdir=evidence/replay
else
  logdir=evidence
fi

echo "=== Toolchain Check ===" | tee "$logdir"/build.log
lean --version | tee -a "$logdir"/build.log
lake --version | tee -a "$logdir"/build.log
echo "lean-toolchain: $(cat lean-toolchain)" | tee -a "$logdir"/build.log

echo "" | tee -a "$logdir"/build.log
echo "=== Clean Build (lake clean && lake build) ===" | tee -a "$logdir"/build.log
lake clean
lake build 2>&1 | tee -a "$logdir"/build.log

echo "" | tee -a "$logdir"/build.log
echo "=== Axiom Audit (B2/AxiomAudit.lean) ===" | tee -a "$logdir"/build.log
LEAN_PATH=.lake/build/lib lean B2/AxiomAudit.lean 2>&1 | tee "$logdir"/axioms.log

echo "" | tee -a "$logdir"/build.log
echo "=== Checking Zero sorryAx / Zero Custom Axioms ===" | tee -a "$logdir"/build.log
python3 - "$logdir" <<'AUDIT'
import pathlib, re, sys
logs = pathlib.Path(sys.argv[1])
build = (logs / "build.log").read_text()
assert "Build completed successfully" in build
assert not re.search(r"(?im)^(?:warning|error):|⚠", build)
names = re.findall(r"^#print axioms (\S+)", pathlib.Path("B2/AxiomAudit.lean").read_text(), re.M)
assert len(names) == len(set(names)) == 40
entries = (logs / "axioms.log").read_text().splitlines()
assert len(entries) == 40
for name, line in zip(names, entries):
    if line == f"'{name}' does not depend on any axioms":
        continue
    prefix = f"'{name}' depends on axioms: ["
    assert line.startswith(prefix) and line.endswith("]"), line
    assert set(line[len(prefix):-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line
AUDIT
echo "PASS: Verified all 40 theorem dependencies." | tee -a "$logdir"/build.log

echo "" | tee -a "$logdir"/build.log
echo "=== Checking for custom axiom and opaque declarations ===" | tee -a "$logdir"/build.log
if grep -rnE "^[[:space:]]*(axiom|opaque)[[:space:]]" B2.lean B2/*.lean; then
  echo "FAIL: custom axiom/opaque declaration found!" >&2
  exit 1
fi
echo "PASS: No custom axiom or opaque declarations." | tee -a "$logdir"/build.log

echo "" | tee -a "$logdir"/build.log
echo "=== STAGE 2B VERIFICATION COMPLETE: ALL CHECKS PASSED ===" | tee -a "$logdir"/build.log
