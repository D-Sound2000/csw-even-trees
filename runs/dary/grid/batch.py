"""Bounded discriminator for two orientations of the mixed centered determinant."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
root=here.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('manifest')
parser.add_argument('--live',action='store_true')
args=parser.parse_args()
manifest=here/args.manifest
out=here/manifest.stem
if args.live: out.mkdir(exist_ok=False)
for i,input_data in enumerate(json.loads(manifest.read_text())):
    prefix=out/str(i)
    inp=json.dumps(input_data).encode()
    cmd=[sys.executable,str(root/'execute.py'),str(here/'diagnostic.py'),'--seconds','30','--steps','2000000']
    if args.live: cmd+=['--run-dir',str(here.parent)]
    proc=subprocess.run(cmd,input=inp,capture_output=True,timeout=40)
    for ext,payload in [('input.json',inp),('out',proc.stdout),('err',proc.stderr),('exit',str(proc.returncode).encode())]:
        file=prefix.with_suffix('.'+ext)
        if args.live: file.write_bytes(payload)
        else: assert file.read_bytes()==payload
print(f'{i+1} guarded jobs')
