import concurrent.futures
import subprocess
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
run=here.parent.parent
root=run.parent.parent
def do(fp):
    out=subprocess.run([sys.executable,str(root/'execute.py'),str(here/'patch.py'),'--seconds','30','--steps','2000000','--run-dir',str(run)],input=fp.read_bytes(),capture_output=True,timeout=35)
    for ext,v in [('.out',out.stdout),('.err',out.stderr),('.exit',str(out.returncode).encode())]:fp.with_suffix(ext).write_bytes(v)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(do,sorted((here/'patch-v1').glob('*.in'))))
