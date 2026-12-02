"""Verify original successful job coverage and exhibit a genuine far-branch control."""
import json
from pathlib import Path
from finite_direct import counts, assignments

here=Path(__file__).resolve().parent
root=here.parent.parent
cases={13:2560,14:2560,15:3072}
report=[]
for k,S in cases.items():
    rows={}
    failures=[]
    covered=pairs=certified=0
    for folder in sorted((root/'adaptive').glob('k'+str(k)+'-S*-step*')):
        for src in sorted(folder.glob('*.json')):
            data=json.loads(src.read_bytes())
            if int(src.with_suffix('.exit').read_text().strip())!=0:
                failures.append([folder.name,data['lo'],data['hi'],src.with_suffix('.err').read_text().strip()]); continue
            result=json.loads(src.with_suffix('.out').read_bytes())
            assert result['k']==k==data['k'] and result['lo']==data['lo'] and result['hi']==data['hi']
            for s in range(data['lo'],data['hi']+1):
                assert s not in rows,(k,s,src)
                rows[s]=src.name
            covered+=1; pairs+=result['pairs']; certified+=result['certified_intervals']
    assert sorted(rows)==list(range(k//3,S)),k
    report.append({'k':k,'successful_jobs':covered,'intervals':certified,'pairs':pairs,'nonzero_executions':failures})

table=counts(151,15)
controls=[]
for k in cases:
    p=k//3
    def score(a,b,c):
        inside=sum(table[k][z] for z in (a,b,c))
        crossing=sum(table[i][a]*table[j][b]*table[l][c] for i,j,l in assignments(k))
        return inside,crossing
    for x in range(p+2,140):
        a,b=score(p,p,x)
        newa,newb=score(p+1,p,x-1)
        gain=newb-b
        lost=a-newa
        if gain>0 and lost>gain:
            even=table[k][x+2*p]
            assert x*(2*p-1)>=2*(p+bool(k%3))*(2*p) and even>=a+b
            controls.append({'k':k,'s':p,'m':p,'x':x,'crossing_gain':gain,'within_loss':lost,'score':a+b,'even':even}); break
    else:
        raise ValueError(k)
print(json.dumps({'archived_cover':report,'genuine_negative_transfers_outside_comparable_region':controls},sort_keys=True))
