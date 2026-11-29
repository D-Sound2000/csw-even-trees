#!/usr/bin/env bash
# Usage: bash ci/verify.sh /absolute/path/to/lean /new/evidence/directory
set -euo pipefail
cd "$(dirname "$0")/.."
lean=${1:?Supply the path to Lean 4.19.0}
evidence=${2:?Supply a new evidence directory}
mkdir "$evidence"
evidence=$(cd "$evidence" && pwd)
exec > >(tee "$evidence/verification.log") 2>&1
export PYTHONDONTWRITEBYTECODE=1
"$lean" --version
python3 --version

# A separate kernel-level audit below checks all transitive theorem dependencies.
python3 - <<'PY'
from pathlib import Path
import re

terms = r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|ofReduceBool|ofReduceNat)\b"
for path in [Path("CSW.lean"), *Path("CSW").rglob("*.lean")]:
    for n, line in enumerate(path.read_text().splitlines(), 1):
        if re.search(terms, line):
            raise SystemExit(f"{path}:{n}: prohibited proof-source token: {line}")
PY

python3 verify.py --lean "$lean" --out "$evidence/build" --jobs 4
LEAN_PATH="$evidence/build/lib" LEAN_ABORT_ON_PANIC=1 "$lean" --trust=0 --stdin <<'LEAN' | tee "$evidence/axioms.txt"
import CSW
#print axioms CSW.finite_even_tree_extremality
#print axioms CSW.balanced_extremality
#print axioms CSW.MathlibInterface.successfulLeafSets_card_le
#print axioms CSW.MathlibInterface.finiteHostMaximum
LEAN
python3 - "$evidence/axioms.txt" <<'PY'
from pathlib import Path
import re, sys
expected = {"CSW.finite_even_tree_extremality", "CSW.balanced_extremality",
            "CSW.MathlibInterface.successfulLeafSets_card_le", "CSW.MathlibInterface.finiteHostMaximum"}
standard = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if m is None or m[1] in found or set(m[2].split(", ")) != standard:
        raise SystemExit(f"Unexpected axiom report: {line}")
    found.add(m[1])
if found != expected:
    raise SystemExit(f"Unexpected audited declarations: {found}")
PY
python3 numerical/verify.py | tee "$evidence/certificate.txt"
python3 numerical/verify_independent.py | tee "$evidence/independent-certificate.txt"
