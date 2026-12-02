"""Replay archived terminal and tail inputs into a separate audit directory."""
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
run=here.parent.parent
root=run.parent.parent
out=here/'guarded-v1'
out.mkdir(exist_ok=True)
cases=[]
for fn in sorted((run/'S2/terminal-rigorous').glob('3-*.in')):
    j,s,h,scale=json.loads(fn.read_text())
    if 8<=j<=23:
        cases.append(('term',fn,run/'S2/terminal-rigorous.py',fn.with_suffix('.json')))
for fn in sorted((run/'baseblock/tails').glob('*.in')):
    cases.append(('tail',fn,run/'baseblock/tails.py',fn.with_suffix('.out')))

def replay(item):
    grp,fn,pgm,reference=item
    target=out/(grp+'-'+fn.stem)
    arg=[sys.executable,str(root/'execute.py'),str(pgm),'--seconds','30','--steps','2000000','--run-dir',str(run)]
    rs=subprocess.run(arg,input=fn.read_bytes(),capture_output=True,timeout=38)
    target.with_suffix('.out').write_bytes(rs.stdout)
    target.with_suffix('.err').write_bytes(rs.stderr)
    target.with_suffix('.exit').write_text(str(rs.returncode))
    assert rs.returncode==0 and json.loads(rs.stdout)==json.loads(reference.read_bytes()),(fn,rs.stderr)
    return grp

if __name__=='__main__':
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        outputs=list(pool.map(replay,cases))
    print(json.dumps({k:outputs.count(k) for k in ['term','tail']}))
