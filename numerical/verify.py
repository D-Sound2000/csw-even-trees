"""Reproduce the mathematical certificate with standard Python, no network."""
import json
import sys
from pathlib import Path
from certificate_core import solve

def main():
    result = solve({"certificate": "CSW-251"})
    expected = json.loads(Path(__file__).with_name("expected_certificate.json").read_text())
    print(json.dumps(result, indent=2))
    count = sum(column[1] for column in result["columns"])
    if result != expected or not result["passed"] or count != 251:
        sys.exit("Certificate or recorded per-column minima disagree.")
    print("PASS: all 251 comparisons and all six exact minima reproduced.")

if __name__ == "__main__":
    main()

