import concurrent.futures
import hashlib
import json
import subprocess
import sys
from pathlib import Path

root=Path(__file__).resolve().parents[4]
out=Path(__file__).resolve().parent/'exact-v1'
out.mkdir(exist_ok=True)
check=out.parent/'check-v1.py'

def job(data):
    key='-'.join(str(t) for t in data)
    name=out/key
    name.with_suffix('.in').write_text(json.dumps(data)+'\n')
    with name.with_suffix('.in').open('rb') as inp, name.with_suffix('.out').open('wb') as result, name.with_suffix('.err').open('wb') as err:
        run=subprocess.run([sys.executable,str(root/'execute.py'),str(check),'--seconds','30','--steps','2000000','--run-dir',str(root/'runs/dary')],stdin=inp,stdout=result,stderr=err)
    name.with_suffix('.exit').write_text(str(run.returncode)+'\n')
    return (key,run.returncode)
cases=[[j,a,min(a+24,13*(j+1))] for j in range(8,24) for a in range(j,13*(j+1)+1,25)]
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    for key,rc in pool.map(job,cases):
        if rc:
            print(key,rc,flush=True)
hist=[0]*5
for data in cases:
    name=out/('-'.join(str(t) for t in data))
    assert name.with_suffix('.exit').read_text().strip()=='0', str(name)
    v=json.loads(name.with_suffix('.out').read_text())
    assert v[:3]==data and len(v[3])==5 and v[3][-1]==0, (data,v)
    hist=[x+y for x,y in zip(hist,v[3])]
print(json.dumps(dict(jobs=len(cases),cells=sum(hist),by_alternative=hist,sha256=hashlib.sha256(check.read_bytes()).hexdigest())))
