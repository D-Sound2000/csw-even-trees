"""Replay every archived adjacent-width TP2 input from a selected Git checkout."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
run = root / "runs/dary/S2"
inputs = sorted((run / "tp-all").glob("*.in"))
assert len(inputs) == 1521

def check(path):
    result = subprocess.run(
        [sys.executable, str(root / "execute.py"), str(run / "tp-all.py"),
         "--seconds", "30", "--steps", "2000000"],
        input=path.read_bytes(), capture_output=True, timeout=60,
    )
    assert result.returncode == int(path.with_suffix(".exit").read_text()) == 0, path
    assert result.stderr == path.with_suffix(".err").read_bytes(), path
    assert result.stdout == path.with_suffix(".json").read_bytes(), path
    return json.loads(result.stdout)[-1]

with ThreadPoolExecutor(max_workers=4) as pool:
    cells = sum(pool.map(check, inputs))
assert cells == 35972, cells
print(f"{len(inputs)} inputs and {cells} exact adjacent-width comparisons reproduced")
