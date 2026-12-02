import json
import subprocess
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
root=base.parents[3]
out=base/'controls-v1'
out.mkdir(exist_ok=True)
tests=[('controls-v1.py',[j,n]) for n in range(1,11) for j in range(1,n+1)]
tests += [('check-v1.py',v) for v in [[True,8,8],[8,7,9],[8,9,8],[8,8,118],{},[8.0,8,8]]]
for idx,(code,v) in enumerate(tests):
    p=out/str(idx)
    p.with_suffix('.in').write_text(json.dumps(v)+'\n')
    with p.with_suffix('.in').open('rb') as fin,p.with_suffix('.out').open('wb') as fout,p.with_suffix('.err').open('wb') as ferr:
        cp=subprocess.run([sys.executable,str(root/'execute.py'),str(base/code),'--seconds','30','--steps','2000000','--run-dir',str(root/'runs/dary')],stdin=fin,stdout=fout,stderr=ferr)
    p.with_suffix('.exit').write_text(str(cp.returncode)+'\n')
    if type(v) is list and len(v)>0 and type(v[0]) is float:
        assert cp.returncode!=0
    else:
        assert cp.returncode==0,(v,cp.returncode)
        result=json.loads(p.with_suffix('.out').read_text())
        if code=='controls-v1.py':
            assert result[:2]==v,(v,result)
        else:
            assert result==['invalid'],(v,result)
print(json.dumps(dict(literal_shape_cases=55,malformed_controls=6,largest_host=10)))
