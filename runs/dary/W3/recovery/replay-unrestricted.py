"""Reproduce the proof-critical third-window guarded certificate from a specified checkout."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import json

root=Path(sys.argv[1]).resolve()
run=root/'runs/dary/W3'
groups=[(run/'B/base-v2',run/'B/base-v2.py'),
        (run/'B/patch-v1',run/'B/patch.py'),
        (run/'coordinator/normalized-v2-data',run/'coordinator/normalized.py')]
def replay(case):
    path,program=case
    proc=subprocess.run([sys.executable,str(root/'execute.py'),str(program),'--seconds','30','--steps','2000000'],
                        input=path.read_bytes(),capture_output=True,timeout=55)
    assert proc.returncode==int(path.with_suffix('.exit').read_bytes())==0,path
    assert proc.stdout==path.with_suffix('.out').read_bytes(),path
    assert proc.stderr==path.with_suffix('.err').read_bytes(),path
for folder,program in groups:
    jobs=[(f,program) for f in sorted(folder.glob('*.in'))]
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(replay,jobs))
    print(folder.name,len(jobs),flush=True)
for d in [4,5]:
    replay((run/f'coordinator/dense-{d}.in',run/'coordinator/dense.py'))
print('dense',2,flush=True)
