"""Package exact research I/O for transport; the guarded interpreter owns mathematics."""
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile

HERE = Path(__file__).resolve().parent
PROGRAMS = {
    "scan1":"recurrence.py", "bridge1":"recurrence.py", "literal1":"literal.py",
    "literal2":"literal_per_host.py", "comparison1":"compare.py", "perhost1":"per_host_check.py",
    "gap1":"gap.py", "jacobi1":"jacobi.py", "spread1":"spread.py", "smoothing1":"recurrence.py",
    "switch1":"switch.py", "dichotomy1":"dichotomy.py", "high1":"higharity.py",
    "near1":"near.py", "high2":"higharity.py", "powers1":"powers.py", "lift1":"lift.py", "star1":"ternary_star_slack.py",
}
def capture():
    records={}
    dest=HERE / "exact-runs.tar.gz"
    with dest.open("wb") as output, gzip.GzipFile(filename="",mode="wb",fileobj=output,mtime=0) as gz, tarfile.open(fileobj=gz,mode="w|") as tar:
        for group, script in PROGRAMS.items():
            root=HERE/group
            sha=hashlib.sha256((HERE/script).read_bytes()).hexdigest()
            count=0
            for path in sorted(root.iterdir()):
                if not path.is_file():
                    continue
                content=path.read_bytes()
                name=path.relative_to(HERE).as_posix()
                meta=tarfile.TarInfo(name); meta.size=len(content)
                tar.addfile(meta,io.BytesIO(content))
                if path.suffix==".exit":
                    count+=1
            records[group]={"program":script,"program_sha256":sha,"jobs":count}
    receipt={"archive_sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),"groups":records}
    (HERE/"exact-runs.index.json").write_text(json.dumps(receipt,indent=2)+"\n")
if __name__=="__main__":
    capture()
