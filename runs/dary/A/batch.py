"""Driver only. Every mathematical computation runs under execute.py."""
import argparse, json, subprocess, sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("script")
p.add_argument("batch")
p.add_argument("job_file")
p.add_argument("--offline",action="store_true")
args=p.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[2]
out=here/args.batch
out.mkdir(exist_ok=False)
jobs=json.loads(Path(args.job_file).read_text())
for i, data in enumerate(jobs):
    base=out / f"{i:04d}"
    base.with_suffix(".input.json").write_text(json.dumps(data)+"\n")
    cmd=[sys.executable,str(root/"execute.py"),str(here/args.script),"--seconds","30","--steps","2000000"]
    if not args.offline:
        cmd+=["--run-dir",str(here.parent)]
    with base.with_suffix(".input.json").open("rb") as inp, base.with_suffix(".output.json").open("wb") as result, base.with_suffix(".stderr").open("wb") as err:
        proc=subprocess.run(cmd,stdin=inp,stdout=result,stderr=err)
    base.with_suffix(".exit").write_text(str(proc.returncode)+"\n")
    if proc.returncode:
        print(i,data,base.with_suffix(".stderr").read_text(),flush=True)
    elif json.loads(base.with_suffix(".output.json").read_text()).get("wins"):
        print("WITNESS",i,base.with_suffix(".output.json").read_text()[:700],flush=True)
        break
