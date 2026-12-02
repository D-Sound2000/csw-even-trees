import subprocess
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[3]
run=root/'runs/dary'
for i,(folder,script,case,ext) in enumerate([
        ('S2/terminal-rigorous','S2/terminal-rigorous.py','3-10-10','.json'),
        ('baseblock/tails','baseblock/tails.py','10','.out'),
        ('S2/ternary-tower-base','S2/ternary-tower-base.py','27-100','.json')]):
    base=run/folder/case
    dest=here/('replay-'+str(i))
    cmd=[sys.executable,str(root/'execute.py'),str(run/script),'--seconds','30','--steps','2000000','--run-dir',str(run)]
    finished=subprocess.run(cmd,input=base.with_suffix('.in').read_bytes(),capture_output=True,timeout=40)
    dest.with_suffix('.out').write_bytes(finished.stdout)
    dest.with_suffix('.err').write_bytes(finished.stderr)
    dest.with_suffix('.exit').write_text(str(finished.returncode)+'\n')
    matched=(finished.returncode==int(base.with_suffix('.exit').read_bytes())==0 and finished.stdout==base.with_suffix(ext).read_bytes() and finished.stderr==base.with_suffix('.err').read_bytes())
    print(folder,case,matched,flush=True)
    if not matched: sys.exit(1)
