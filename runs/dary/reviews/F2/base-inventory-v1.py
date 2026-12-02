import json
from pathlib import Path
home=Path(__file__).resolve().parents[2]
folder=home/'baseblock/jobs'
data=[]
for p in range(5,24):
    covered=[]
    pairs=passed=failed=checks=absorbed=0
    for path in folder.glob(f'{p}-*.in'):
        inp=json.loads(path.read_text())
        assert type(inp) is list and len(inp)==3 and all(type(z) is int for z in inp)
        w,a,b=inp
        assert w==p and p<=a<=b<64*p and path.stem==f'{p}-{a}-{b}'
        if not path.with_suffix('.exit').exists(): continue
        if int(path.with_suffix('.exit').read_text()):
            failed+=1
            continue
        assert path.with_suffix('.err').stat().st_size==0
        value=json.loads(path.with_suffix('.out').read_text())
        assert len(value)==7 and all(type(z) is int for z in value)
        assert value[:3]==inp
        exact=sum(max(0,(2*(p+1)*(s+p)-1)//(2*p-1)-s-1) for s in range(a,b+1))
        assert exact==value[3]
        assert min(value[3:])>=0
        covered.extend(range(a,b+1))
        pairs+=value[3]
        checks+=value[5]
        absorbed+=value[6]
        passed+=1
    missing=sorted(set(range(p,64*p))-set(covered))
    duplicate=len(covered)-len(set(covered))
    data.append([p,passed,failed,pairs,checks,absorbed,len(missing),duplicate,missing[:5]])
print(json.dumps(data))
