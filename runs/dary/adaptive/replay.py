"""Replay every frozen adaptive interval plus its original bounded-run diagnostic."""
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
jobs = sorted(here.glob('k*-S*/[0-9]*.json'))


def replay(inp):
    cmd = [sys.executable, str(root / 'execute.py'), str(here / 'check.py'),
           '--seconds', '30', '--steps', '2000000']
    p = subprocess.run(cmd, input=inp.read_bytes(), capture_output=True, timeout=45)
    assert p.returncode == int(inp.with_suffix('.exit').read_bytes()), inp
    assert p.stdout == inp.with_suffix('.out').read_bytes(), inp
    assert p.stderr == inp.with_suffix('.err').read_bytes(), inp
    return p.returncode


with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    codes = list(pool.map(replay, jobs))
print(json.dumps({'jobs': len(codes), 'successful': codes.count(0),
                  'preserved_budget_failures': len(codes) - codes.count(0)}))
