"""Authenticate bare source inputs with the pinned archive, Lake manifest and Git objects."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile


def git_hash(kind, data):
    header = kind.encode() + b" " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def validated_tree(entries, expected):
    body = bytearray()
    names = {}
    for mode, name, oid in sorted(entries, key=lambda entry:
                                  (entry[1] + ("/" if entry[0] == "040000" else "")).encode()):
        if not name or "/" in name or name in names or len(oid) != 40:
            raise ValueError("Invalid Git tree entry")
        body.extend(mode.lstrip("0").encode() + b" " + name.encode() + b"\0" + bytes.fromhex(oid))
        names[name] = (mode, oid)
    if git_hash("tree", body) != expected:
        raise ValueError(f"Corrupt Git tree {expected}")
    return names


def extract_checked(archive, dest, project, lockfile):
    lock = json.loads(lockfile.read_bytes())
    if hashlib.sha256(archive.read_bytes()).hexdigest() != lock["archive_sha256"]:
        raise ValueError("Archive SHA-256 mismatch")
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    by_name = {p["name"]: p for p in manifest["packages"]}
    dest.mkdir(parents=True, exist_ok=False)
    with tarfile.open(archive) as tar:
        data = {}
        for entry in tar:
            name = PurePosixPath(entry.name)
            if (entry.name in data or not entry.isfile() or name.is_absolute()
                    or ".." in name.parts or str(name) != entry.name):
                raise ValueError(f"Unexpected archive entry {entry.name}")
            data[entry.name] = tar.extractfile(entry).read()
    proof = json.loads(data.pop("git-provenance.json"))
    if set(proof["root_commits"]) != set(lock["packages"]):
        raise ValueError("Package provenance mismatch")
    for pkg, item in lock["packages"].items():
        official = by_name[pkg]
        if item["commit"] != official["rev"] or official["url"] != "https://github.com/" + item["repository"]:
            raise ValueError(f"Lake pin mismatch for {pkg}")
        commit = proof["root_commits"][pkg]
        if (git_hash("commit", commit.encode()) != item["commit"]
                or commit.splitlines()[0] != "tree " + item["tree"]):
            raise ValueError(f"Wrong Git commit {pkg}")
    trees = {oid: validated_tree(entries, oid) for oid, entries in proof["trees"].items()}
    widget_hashes = lock["widget_resources_sha256"]
    if proof["generated_widget_resources"] != widget_hashes:
        raise ValueError("Widget resource list mismatch")
    if set(data) != set(proof["git_paths"]) | set(widget_hashes):
        raise ValueError("Unexpected or missing source input")
    for name, (pkg, upstream) in proof["git_paths"].items():
        oid = lock["packages"][pkg]["tree"]
        for part in upstream.split("/"):
            mode, oid = trees[oid][part]
        if mode != "100644" or git_hash("blob", data[name]) != oid:
            raise ValueError(f"Pinned source mismatch {pkg}/{upstream}")
        if name.startswith("src/") and name[4:] != upstream:
            raise ValueError(f"Unexpected Lean source mapping {name}")
    for name, sha in widget_hashes.items():
        if hashlib.sha256(data[name]).hexdigest() != sha:
            raise ValueError(f"Widget resource mismatch {name}")
    for name, contents in data.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(contents)
    return dest / "src"
