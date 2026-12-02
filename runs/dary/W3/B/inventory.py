from collections import Counter
import json
from pathlib import Path
h=Path(__file__).resolve().parent
cover=Counter()
patch=Counter()
observed=Counter()
tot=[0,0,0,0]
jobs=0
for fn in sorted((h/'base-v2').glob('*.in')):
    if fn.with_suffix('.exit').read_text()!='0':continue
    d,p,lo,hi=json.loads(fn.read_text())
    row=json.loads(fn.with_suffix('.out').read_text())
    assert [d,p,lo,hi]==row[:4]
    cells=0
    for s in range(lo,hi+1):
        cover[d,p,s]+=1
        end=((d-1)*(p+1)*(s+p)-1)//((d-1)*p-1)
        cells+=max(0,end-s-1)
    assert cells==row[4]
    for s,a,b in row[6]:
        assert lo<=s<=hi and s+2<=a<=b
        for x in range(a,b+1):patch[d,p,s,x]+=1
    assert cells==sum(row[5])+sum(b-a+1 for s,a,b in row[6])
    for i in range(3):tot[i]+=row[5][i]
    tot[3]+=cells-sum(row[5]);jobs+=1
expected=Counter((d,p,s) for d in range(4,12) for p in range(3,d*((24+d-1)//d)) for s in range(p,24*p))
assert cover==expected
direct=absorbed=pjobs=0
for fn in sorted((h/'patch-v1').glob('*.in')):
    assert fn.with_suffix('.exit').read_text()=='0'
    d,p,ranges=json.loads(fn.read_text())
    row=json.loads(fn.with_suffix('.out').read_text())
    assert row[:2]==[d,p] and row[2]==sum(b-a+1 for s,a,b in ranges)
    for s,a,b in ranges:
        for x in range(a,b+1):observed[d,p,s,x]+=1
    direct+=row[3];absorbed+=row[4];pjobs+=1
assert observed==patch and all(v==1 for v in observed.values())
print(json.dumps(dict(jobs=jobs,patch_jobs=pjobs,capacity_rows=len(cover),extreme_pairs=sum(tot),dense=tot[0],relative_gain=tot[1],signed=tot[2],patched=tot[3],literal_subcases=direct,direct_absorptions=absorbed)))
