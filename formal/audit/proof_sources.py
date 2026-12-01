"""Check every project proof module for admissions and unsafe trust shortcuts."""
from pathlib import Path
import re

FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|unsafe|implemented_by|"
    r"extern|ofReduceBool|ofReduceNat)\b"
)
DELIMITERS = re.compile(r'/-|-/|--|"|\\.')


def code_fragments(source):
    """Skip Lean's nested comments and keep the source offsets for diagnostics."""
    depth = 0
    quoted = False
    start = cursor = 0
    while match := DELIMITERS.search(source, cursor):
        token = match.group()
        cursor = match.end()
        if depth:
            if token == "/-":
                depth += 1
            elif token == "-/":
                depth -= 1
                if depth == 0:
                    start = cursor
        elif quoted:
            if token == '"':
                quoted = False
        elif token == '"':
            quoted = True
        elif token == "/-":
            yield start, source[start:match.start()]
            depth = 1
        elif token == "--":
            yield start, source[start:match.start()]
            newline = source.find("\n", cursor)
            cursor = len(source) if newline == -1 else newline
            start = cursor
    if depth:
        raise ValueError("Unterminated Lean block comment")
    yield start, source[start:]


def scan_file(file):
    path = Path(file)
    source = path.read_text()
    if not FORBIDDEN.search(source):
        return
    for offset, fragment in code_fragments(source):
        for match in FORBIDDEN.finditer(fragment):
            # A transitive dependency report is a read-only Lean command.
            prefix = source[:offset + match.start()]
            if match.group() == "axioms" and prefix.endswith("#print "):
                continue
            line = prefix.count("\n") + 1
            raise ValueError(f"{path}:{line}: prohibited proof-source token {match.group()}")


def scan_project(root, name):
    files = list((root / name).rglob("*.lean"))
    entry = root / f"{name}.lean"
    if entry.is_file():
        files.append(entry)
    for path in files:
        scan_file(path)
    return len(files)
