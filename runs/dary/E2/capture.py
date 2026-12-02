"""Package exact research I/O for transport; the guarded interpreter owns mathematics."""
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile

HERE = Path(__file__).resolve().parent
PROGRAMS = {
    "diag": "diagnostic.py", "occupation": "occupied.py",
    "block-certificate": "block.py", "constants-check": "constants.py",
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
