"""Check the independent depth/LCA program against the archived exact results."""
import json
from pathlib import Path
from independent_core import solve


def main():
    result = solve({"task": "certificate"})
    expected = json.loads(Path(__file__).with_name("independent_expected.json").read_text())
    if result != expected or result.get("comparisons") != 251:
        raise SystemExit("Independent certificate mismatch")
    print("PASS: depth/LCA count reproduces 251 comparisons and all minimizing hosts.")


if __name__ == "__main__":
    main()
