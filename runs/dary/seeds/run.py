"""Fixed finite packets for the primitive ternary seeds through eleven."""
import argparse
import json
from pathlib import Path
import hashlib
import tarfile
import subprocess
import sys

p=Path(__file__).resolve().parent
root=p.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('--live',action='store_true')
parser.add_argument('--seeds',type=int,nargs='+',default=[4,5,7,8,10,11])
args=parser.parse_args()
folder=p/'finite'
if args.live: folder.mkdir(exist_ok=True)
archive=None
if not args.live:
    archive_path=p/'finite.tar.gz'
    assert hashlib.sha256(archive_path.read_bytes()).hexdigest()==(p/'finite.sha256').read_text().split()[0]
    archive=tarfile.open(archive_path,'r:gz')
for j in args.seeds:
    S=json.loads((p/f'radius{j}.out').read_bytes())['S']
    for lo in range(1,S,128):
        hi=min(lo+127,S-1)
        name=folder/f'{j}-{lo}'
        inp=json.dumps(dict(d=3,p=j,lo=lo,hi=hi)).encode()
        cmd=[sys.executable,str(root/'execute.py'),str(p/'check.py'),'--seconds','30','--steps','2000000']
        if args.live: cmd+=['--run-dir',str(p.parent)]
        proc=subprocess.run(cmd,input=inp,capture_output=True,timeout=40)
        for ext,value in [('json',inp),('out',proc.stdout),('err',proc.stderr),('exit',str(proc.returncode).encode())]:
            f=name.with_suffix('.'+ext)
            if args.live:
                with f.open('xb') as out: out.write(value)
            else: assert archive.extractfile("./"+f.name).read()==value
        if proc.returncode or not json.loads(proc.stdout).get('ok'): sys.exit(f'Failed {name}: {proc.stderr!r} {proc.stdout!r}')
    print(f'PASS {j}, every 1..{S-1}',flush=True)
