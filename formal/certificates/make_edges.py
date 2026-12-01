#!/usr/bin/env python3
"""Produce independent finite order certificates at every size needed by the range proofs."""
import argparse
import json
import math
import re
from pathlib import Path

from make_corners import joins
from make_low import children, calc, slices


def limit(d,j):
    row_end=13*(j+1)+1 if d==3 else 24*(j+1)
    norm=((d-1)*(d*j+1)*(row_end+j+2)-1)//((d-1)*d*j-1)
    small=((d-1)*(j+1)*(25*j)-1)//((d-1)*j-1)
    return max(j+2,row_end+1,24*j+1,norm+2,small+2)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sparse",type=Path)
    parser.add_argument("low",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    dest=args.output/"Dary"
    dest.mkdir(parents=True,exist_ok=True)
    values={}
    names={}
    decl=re.compile(r"^theorem ((?:l?v)_(\d+)_(\d+)_(\d+)) : .* = (\d+) :=$",re.M)
    for base,pattern in [(args.sparse,"SparseValues*.lean"),(args.low,"CertLowValues*.lean")]:
        for file in (base/"Dary").glob(pattern):
            for nm,i,k,n,z in decl.findall(file.read_text()):
                key=(int(i),int(k),int(n))
                if key in names:
                    raise ValueError(f"Repeated declaration {key}")
                names[key]=nm
                values[key]=int(z)
    order=[]
    stats={}
    for d in range(3,12):
        widths=range(8 if d==3 else 3, d*math.ceil(24/d))
        hi={j:limit(d,j) for j in widths}
        todo=[(d,k,n) for j in widths for n in range(hi[j]+1) for k in (j,j+1)]
        new=set()
        while todo:
            key=todo.pop()
            if key in names or key in new:
                continue
            new.add(key)
            todo.extend(children(*key))
        deps=[f"SparseValues{d}","CertFiniteOrder"]
        if d>3:
            deps.append(f"CertLowDegree{d}Part001")
        def emit(stem, blocks):
            nonlocal deps
            for idx,block in enumerate(blocks,1):
                nm=f"CertEdge{stem}{d}Part{idx:03d}"
                head=[*(f"import Dary.{n}" for n in deps),"","namespace Dary.CertFiniteOrder",
                      "open Dary.Profile Dary.Sparse Dary.CertLow","open Dary.CertNormalized (single join)"]
                code="\n".join(head+list(block)+["end Dary.CertFiniteOrder"])+"\n"
                (dest/(nm+".lean")).write_text(code)
                deps=[nm]
                order.append("Dary."+nm)
        def recurrence():
            for key in sorted(new,key=lambda key:(key[2],key[1])):
                _,k,n=key
                deps=children(*key)
                z=calc(*key,[values[c] for c in deps])
                values[key]=z
                nm=f"cellvalue_{d}_{k}_{n}"
                names[key]=nm
                if k==0: proof=f"evenCount_empty {d} (by decide) {n}"
                elif k==1: proof=f"evenCount_one {d} (by decide) {n}"
                elif n<k: proof=f"evenCount_past {d} (by decide) (by decide)"
                elif n<=d: proof=f"(small {d} {k} {n} (by decide) (by decide) (by decide) (by decide)).trans (by decide)"
                else: proof=f"step {d} {k} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(names[c] for c in deps)+" (by decide)"
                yield f"theorem {nm} : evenCount {d} (by decide) {k} {n} = {z} :=\n  {proof}\n"
        emit("Values",slices(list(recurrence()),256))
        pointblocks=[]
        columns=[]
        for p in widths:
            N=hi[p]
            colblocks=[]
            points=[]
            def finish_group(last):
                first=last-len(points)+1
                name=f"sub_{d}_{p}_{first}_{last}"
                joined=joins([f"(single {v})" for v in points])
                stmt=f"theorem {name} : CertNormalized.On (edge (profile {d} {p} (by decide)) {p}) {first} {last+1} :=\n  {joined}"
                pointblocks.append(stmt)
                colblocks.append(name)
                points.clear()
            for n in range(N+1):
                ids=[(d,k,min(m,N)) for m in (n,n+1,n+2) for k in (p,p+1)]
                f,g,fp,gp,fpp,gpp=(values[c] for c in ids)
                if not ((n<p or f>0) and (n<=p or g>0) and f<=fp and g<=gp
                    and (n<p or fpp*f<=fp*fp) and (n<=p or gpp*g<=gp*gp) and g*fp<=gp*f):
                    raise ValueError(f"Interval monotonicity failure at {(d,p,n)}")
                nm=f"edge_{d}_{p}_{n}"
                pointblocks.append(f"theorem {nm} : edge (profile {d} {p} (by decide)) {p} {n} :=\n  edge_from_values "+" ".join(names[c] for c in ids)+" (by decide)\n")
                points.append(nm)
                if len(points)==50 or n==N:
                    finish_group(n)
            nm=f"column_{d}_{p}"
            columns.append(nm)
            pointblocks.append(f"theorem {nm} : column {d} {p} := by\n  intro hd\n  exact {joins(colblocks)}\n")
        emit("Check",slices(pointblocks,200))
        emit("Degree",[[f"theorem degree_{d} : degree {d} :=\n  "+joins([f"(single {col})" for col in columns])]])
        stats[d]={"newValues":len(new),"cells":sum(n+1 for n in hi.values()),"columns":len(hi)}
    final=[*(f"import Dary.CertEdgeDegree{d}Part001" for d in range(3,12)),
        "", "namespace Dary.CertFiniteOrder","open Dary.CertNormalized (single join)",
        "theorem degrees : CertNormalized.On degree 3 12 :=", "  "+joins([f"(single degree_{d})" for d in range(3,12)]),
        "", "theorem all_ordered {d p : Nat} (lo : 3 ≤ d) (hi : d ≤ 11)",
        "    (pl : first d ≤ p) (ph : p < d*CertNormalized.digitLo d) :",
        "    CertLow.Order (profile d p (by omega)) p :=",
        "  certified_order (by omega) (degrees d lo (by omega) p pl ph)",
        "", "end Dary.CertFiniteOrder"]
    (dest/"CertEdgeAll.lean").write_text("\n".join(final)+"\n")
    order.append("Dary.CertEdgeAll")
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(json.dumps(stats))


if __name__=="__main__":
    main()
