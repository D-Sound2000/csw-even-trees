"""Audit all successful inputs as an exact disjoint cover of the finite domain."""
import json
from pathlib import Path
here=Path(__file__).resolve().parent
seen={p:set() for p in range(5,24)}
pairtot=intervals=zero=direct=accepted=0
for input_path in (here/'jobs').glob('*.in'):
    if int(input_path.with_suffix('.exit').read_bytes())!=0:
        continue
    data=json.loads(input_path.read_bytes())
    p,lo,hi,tests,blocks,explicit,absorbed=json.loads(input_path.with_suffix('.out').read_bytes())
    assert [p,lo,hi]==data
    assert tests==sum(max(0,(2*(p+1)*(s+p)-1)//(2*p-1)-s-1) for s in range(lo,hi+1))
    assert not seen[p].intersection(range(lo,hi+1))
    seen[p].update(range(lo,hi+1));pairtot+=tests;intervals+=blocks;direct+=absorbed;zero+=explicit;accepted+=1
assert all(seen[p]==set(range(p,64*p)) for p in seen)
print(json.dumps({'jobs':accepted,'pairs':pairtot,'intervals':intervals,'explicit':zero,'direct':direct}))
