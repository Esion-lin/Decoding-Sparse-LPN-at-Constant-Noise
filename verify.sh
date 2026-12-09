#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--inside-lake" ]]; then
  exec lake env bash ./verify.sh --inside-lake
fi

proof_dir=$(mktemp -d "${TMPDIR:-/tmp}/sparse-lpn-lean.XXXXXXXX")
trap 'rm -rf "$proof_dir"' EXIT
mkdir -p "$proof_dir/SparseLPN"
export LEAN_PATH="$proof_dir:${LEAN_PATH:-}"
lean --version

# Build only paper modules from source, using the pinned mathlib olean cache.
for unit in ExactWeight Decoding Profile PairChecks Spectrum Isolation Scales Reservoir Descent Likelihood DenseRows Tree BlockWidth ReservedBatches PairShell; do
  lean -DwarningAsError=true -o "$proof_dir/SparseLPN/$unit.olean" "SparseLPN/$unit.lean"
  echo "checked SparseLPN.$unit"
done
lean -DwarningAsError=true -o "$proof_dir/SparseLPN.olean" SparseLPN.lean
lean -DwarningAsError=true AxiomAudit.lean > "$proof_dir/axioms.txt"
python3 - "$proof_dir/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys
raw = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw):
    found[name] = {x.strip() for x in deps.split(",") if x.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", raw):
    found[name] = set()
expected = set()
for path in Path("SparseLPN").glob("*.lean"):
    content = path.read_text()
    if re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\s", content, re.M):
        raise SystemExit(f"unverified proof construct in {path}")
    for name in re.findall(r"^theorem\s+([\w']+)", content, re.M):
        expected.add(f"SparseLPN.{path.stem}.{name}")
if set(found) != expected:
    raise SystemExit(f"audit coverage mismatch: {sorted(set(found) ^ expected)}")
for name, deps in found.items():
    if deps - allowed:
        raise SystemExit(f"unexpected axioms for {name}: {sorted(deps - allowed)}")
print(f"Checked {len(expected)} public theorems. Axiom dependencies: {', '.join(sorted(set().union(*found.values())))}.")
PY
