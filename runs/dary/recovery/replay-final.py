"""Compare bounded terminal, tail, and tower certificates against their exact records."""
from pathlib import Path
import json
import subprocess
import sys

root=Path(__file__).resolve().parents[3]
run=root/'runs/dary'
sets=[('S2/terminal-rigorous','S2/terminal-rigorous.py','.json'),
      ('baseblock/tails','baseblock/tails.py','.out'),
      ('S2/ternary-tower-base','S2/ternary-tower-base.py','.json')]
for folder,program,ext in sets:
    checked=0
    for inp in sorted((run/folder).glob('*.in')):
        values=json.loads(inp.read_bytes())
        if 'terminal-rigorous' in folder and (not 8<=values[0]<=23 or values[3]!=3): continue
        cmd=[sys.executable,str(root/'execute.py'),str(run/program),'--seconds','30','--steps','2000000']
        proc=subprocess.run(cmd,input=inp.read_bytes(),capture_output=True,timeout=45)
        assert proc.returncode==int(inp.with_suffix('.exit').read_bytes())==0,inp
        assert inp.with_suffix(ext).read_bytes()==proc.stdout,inp
        assert inp.with_suffix('.err').read_bytes()==proc.stderr,inp
        checked+=1
    print(folder,checked,flush=True)
    assert checked=={'S2/terminal-rigorous':99,'baseblock/tails':19,'S2/ternary-tower-base':360}[folder]
