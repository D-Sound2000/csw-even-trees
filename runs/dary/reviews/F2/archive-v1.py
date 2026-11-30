import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
root=here.parents[3]
claimed=root/'runs/dary/S2/terminal-rigorous'
dest=here/'archive-v1'
dest.mkdir(exist_ok=True)
jobs=[]
candidate_by_name={}
for j in range(8,24):
    covered=[]
    for path in claimed.glob(f'3-{j}-*.in'):
        v=json.loads(path.read_text())
        assert type(v) is list and len(v)==4 and all(type(i) is int for i in v)
        assert v[0]==j and j<=v[1]<=v[2]<=13*(j+1) and v[3]==3
        assert path.with_suffix('.exit').read_text().strip()=='0' and path.with_suffix('.err').stat().st_size==0
        cert=json.loads(path.with_suffix('.json').read_text())
        assert cert[:4]==v and cert[5:]==[0,[]]
        covered.extend(range(v[1],v[2]+1))
        jobs.append((path.stem,v[:3]))
        candidate_by_name[path.stem]=cert[4]
    assert sorted(covered)==list(range(j,13*(j+1)+1))
def replay(job):
    key,inp=job
    path=dest/key
    path.with_suffix('.in').write_text(json.dumps(inp)+'\n')
    with path.with_suffix('.in').open('rb') as fin,path.with_suffix('.out').open('wb') as fout,path.with_suffix('.err').open('wb') as ferr:
        cp=subprocess.run([sys.executable,str(root/'execute.py'),str(here/'check-v1.py'),'--seconds','30','--steps','2000000','--run-dir',str(root/'runs/dary')],stdin=fin,stdout=fout,stderr=ferr)
    path.with_suffix('.exit').write_text(str(cp.returncode)+'\n')
    assert cp.returncode==0,(key,cp.returncode)
    actual=json.loads(path.with_suffix('.out').read_text())
    assert actual==inp+[candidate_by_name[key]+[0]],(inp,actual,candidate_by_name[key])
    return actual[3]
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    outcomes=list(pool.map(replay,jobs))
print(json.dumps(dict(original_files=len(jobs),counts=[sum(a[i] for a in outcomes) for i in range(5)])))
