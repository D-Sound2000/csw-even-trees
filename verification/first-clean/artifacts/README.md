# Compiled Lean project objects

The archive holds the 1,900 project modules used in the first accepted unrestricted build. Its 1,882 d-ary modules include the 1,695 generated proof modules. The other 18 modules come from the pinned binary proof. The first build resumed its original checkout with 1,180 receipt-validated objects and compiled the remaining 720. The second independent build has separate evidence.

Each object was checked against its successful module receipt before archiving and again by reading the uncompressed archive. The top-level result is `Dary.olean`, SHA-256 `2bdc552bb63ee791f4410fa2e2b4aeacaaceaa463a0b4d7703f26bddb33cc647`. The manifest covers every module. Archive entries are sorted by relative path with fixed timestamp, ownership and permissions. The tar stream uses Zstandard compression. `build-info.json` records the combined archive digest, byte count and parts in order.

## Restore and verify

Run these commands in the directory containing this README. They require Python 3 and the Zstandard command-line utility. Choose a fresh directory named `restored-oleans`.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir restored-oleans
python3 - <<'PY'
import hashlib
import json
from pathlib import Path

info = json.loads(Path('build-info.json').read_text())
digest = hashlib.sha256()
with Path('restored-oleans/objects.tar.zst').open('xb') as archive:
    for name in info['pieces']:
        block = Path(name).read_bytes()
        digest.update(block)
        archive.write(block)
if digest.hexdigest() != info['compressed_sha256']:
    raise SystemExit('Combined archive digest mismatch')
PY
zstd -qdc restored-oleans/objects.tar.zst | tar -xf - -C restored-oleans
(cd restored-oleans && shasum -a 256 -c ../objects.sha256)
```

## Load the theorem

The objects were produced on ARM64 macOS with Lean 4.19.0. Use the matching Lean, its standard library, and the external mathlib environment to load the objects. The pinned mathlib commit's Lake manifest selects its transitive package revisions.

| Input | Revision |
|---|---|
| D-ary project | `c9d1bc8a6623fd62427d174da7f64527605b89ef` |
| Binary CSW project | `8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e` |
| Lean 4.19.0 | `6caaee842e9495688c1567e78c0e68dbb96942aa` |
| mathlib4 | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

With the d-ary source checkout at its pinned revision and a built mathlib search path, run the fixed-statement and transitive axiom audit. Set the two paths to the locations on your machine. If a different platform or mathematics cache rejects the prebuilt objects, the source verification workflow supplies a clean compilation.

```sh
export DARY_SOURCE=/absolute/path/to/dary
export DARY_DEPENDENCY_PATH=/absolute/mathlib/olean/search/path
export DARY_LEAN="$(command -v lean)"
export LEAN_PATH="$(pwd)/restored-oleans:$DARY_DEPENDENCY_PATH"
python3 -B "$DARY_SOURCE/formal/audit/check.py" Unrestricted
```

`DARY_DEPENDENCY_PATH` may include multiple colon-separated directories from a pinned `lake env`; use absolute paths because the verifier changes working directory. The source-build command and dependency setup are in `.github/workflows/lean.yml` at the d-ary proof revision. Verifying the artifact hashes alone establishes byte identity. The audit additionally checks the formal statement, axiom dependencies, and the reachable certificate lemmas.
