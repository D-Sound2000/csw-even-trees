import json
import subprocess
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[3]
run=root/'runs/dary'
name=sys.argv[1]
directory=here/(name+'-jobs')
directory.mkdir(exist_ok=True)
items=json.loads((here/(name+'-inputs.json')).read_bytes())
for i,value in enumerate(items):
    dest=directory/str(i)
    if dest.with_suffix('.exit').exists(): continue
    dest.with_suffix('.in').write_text(json.dumps(value)+'\n')
    cmd=[sys.executable,str(root/'execute.py'),str(here/(name+'.py')),'--seconds','30','--steps','2000000','--run-dir',str(run)]
    finished=subprocess.run(cmd,input=dest.with_suffix('.in').read_bytes(),capture_output=True,timeout=40)
    dest.with_suffix('.out').write_bytes(finished.stdout)
    dest.with_suffix('.err').write_bytes(finished.stderr)
    dest.with_suffix('.exit').write_text(str(finished.returncode)+'\n')
    print(i,value,finished.returncode,flush=True)
