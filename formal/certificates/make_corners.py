#!/usr/bin/env python3
"""Emit Lean proofs that the archived normalized corners cover their full domain."""
import argparse
import json
from pathlib import Path


def joins(items):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return f"(join {joins(items[:mid])} {joins(items[mid:])})"


def degree_source(degree):
    d = degree["d"]
    lines = [f"import Dary.SparseEndpoints{d}", "import Dary.CertNormalized", "",
             "namespace Dary.CertNormalized", "open Dary.Profile Dary.Sparse", ""]
    by_digit = {}
    for dd, j, lo, hi, a, method in degree["certificates"]:
        if dd != d:
            raise ValueError("degree mismatch")
        name = f"rows_{d}_{j}_{lo}_{hi}"
        point = f"e_{d}_{j}_{lo}_{hi}"
        by_digit.setdefault(j, []).append(name)
        lines.extend([f"theorem {name} : On (row (evenCount {d} (by decide)) {d} {j}) {lo} {hi + 1} := by"])
        if method == "dense":
            lines.append("  exact denseRows (by decide)")
            continue
        lines.append(f"  apply mixedRows (a := {a}) (by decide) (by decide)")
        top = ((d-1)*(d*j+1)*(hi+j+2)-1)//((d-1)*d*j-1)
        if top < a:
            lines.append("  · exact Or.inl (by decide)")
        else:
            lines.append(f"  · exact Or.inr {point}_growth")
        if method == "outer":
            lines.append("  · exact Or.inl (by decide)")
        elif method == "nonloss":
            lines.append(f"  · exact Or.inr (Or.inl ⟨by decide, {point}_residual⟩)")
        elif method == "credit":
            lines.append(f"  · exact Or.inr (Or.inr ⟨by decide, {point}_residual⟩)")
        else:
            raise ValueError(f"Unknown row tag {method}")
    digits = []
    for j, names in by_digit.items():
        name = f"digit_{d}_{j}"
        lines.extend(["", f"theorem {name} : digit {d} {j} := by", "  intro hd", "  exact " + joins(names)])
        digits.append(f"(single {name})")
    lines.extend(["", f"theorem degree_{d} : degree {d} :=", "  "+joins(digits), "", "end Dary.CertNormalized"])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = json.loads(args.fixtures.read_text())
    ids = [r["d"] for r in rows]
    if ids != list(range(3, 12)):
        raise ValueError("Archive must contain the complete arity range")
    folder = args.output / "Dary"
    folder.mkdir(parents=True, exist_ok=True)
    for record in rows:
        (folder / f"CertNormalized{record['d']}.lean").write_text(degree_source(record))
    names = [f"Dary.CertNormalized{d}" for d in ids]
    final = [*(f"import {n}" for n in names), "", "namespace Dary.CertNormalized",
             "theorem degrees : On degree 3 12 :=", "  "+joins([f"(single degree_{d})" for d in ids]),
             "", "theorem all_corners {d j s x : Nat} (dlo : 3 ≤ d) (dhi : d ≤ 11)",
             "    (jlo : digitLo d ≤ j) (jhi : j < d*digitLo d) (sl : j ≤ s) (sh : s < rowStop d j)",
             "    (xl : s ≤ x) (xh : x ≤ Dary.Terminal.top d j s) :",
             "    corner (Dary.Profile.evenCount d (by omega)) d j s x :=",
             "  degrees d dlo (by omega) j jlo jhi (by omega) s sl sh x xl xh",
             "", "end Dary.CertNormalized"]
    (folder / "CertNormalizedAll.lean").write_text("\n".join(final)+"\n")
    (args.output / "module-order.txt").write_text("\n".join(names+["Dary.CertNormalizedAll"])+"\n")


if __name__ == "__main__":
    main()
