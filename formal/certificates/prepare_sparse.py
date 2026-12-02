#!/usr/bin/env python3
"""Expose literal coordinates to Lean's simplifier without unfolding the recursive count."""
import argparse
from pathlib import Path
import re


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated",type=Path)
    args=parser.parse_args()
    law=re.compile(r"theorem (point_(\d+)_(\d+)_(\d+)) : predicate \d+ \d+ \d+ := by\n  simp only \[predicate, dif_pos \(by decide : 2 ≤ \d+\), ([^\]]+)\] <;> decide")
    for file in (args.generated/"Dary").glob("SparseTPDegree*.lean"):
        def replacement(m):
            name,ds,js,ns,refs=m.groups()
            d,j,n=map(int,(ds,js,ns))
            def at(k,x): return f"(Dary.Profile.evenCount {d} (by decide) {k} {x})"
            f,g,fp,gp=at(j,n),at(j+1,n),at(j,n+1),at(j+1,n+1)
            cmp=f"{g}*{fp} ≤ {f}*{gp}" if n<d*j-1 else f"{f}*{g} + 2^{j}*{n}*({g}*{fp}) ≤ 2^{j}*{n}*({f}*{gp})"
            return f"theorem {name} : predicate {d} {j} {n} := by\n  change {cmp}\n  simp only [{refs}] <;> decide"
        old=file.read_text()
        new=law.sub(replacement,old)
        if new != old:
            file.write_text(new)


if __name__=="__main__":
    main()
