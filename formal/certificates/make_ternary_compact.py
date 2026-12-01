#!/usr/bin/env python3
"""Compress ternary p=5,...,23 root comparisons into kernel-checkable boxes."""
import argparse
import json
from pathlib import Path
import re

from make_corners import joins
from make_low import children, slices
from third_data import profile, difference


def top(p, s):
    return (2*(p+1)*(s+p)-1)//(2*p-1)


def mass_keys(p, s, x):
    return [(3,j,n) for j,n in ((p,s),(p+1,s),(p,x),(p+1,x),(p,x-2),(p,(x+1)//3))]


def mass_passes(p, s, x):
    if s < p+1 or (x+1)//3 > s:
        return False
    f, g, fx, gx, ft, fa = [profile(*k) for k in mass_keys(p,s,x)]
    denominator = fx*g
    numerator = gx*f
    return 4*ft*fa*denominator + numerator*f*f <= 2*denominator*f*f


def patch_keys(p, s, x, b):
    return [(3,j,n) for n in (s,x,s+1,x-1) for j in (p,p+1)] + [
        (3,3*p+b,n) for n in (s,x,s+1,x-1)]


def patch_passes(p,s,x,b):
    a,c,e,g,i,j,l,m,old_s,old_x,new_s,new_x = [profile(*k) for k in patch_keys(p,s,x,b)]
    q = [i*l-a*e, i*m+j*l-a*g-c*e, j*m-c*g, 0]
    return min(q) >= 0 and old_s+old_x <= new_s+new_x + a*q[b]+(c*q[b-1] if b else 0)


def boxes(p, a, h):
    """Split only until an all-row rectangle or a singleton row is covered."""
    z = top(p,h)
    if mass_passes(p,a,z):
        yield (a,h,z,())
    elif a < h:
        m = (a+h)//2
        yield from boxes(p,a,m)
        yield from boxes(p,m+1,h)
    else:
        lower = a+2
        first = z
        while first >= lower and not mass_passes(p,a,first):
            first -= 1
        patches = tuple(range(max(first+1,lower),z+1))
        for x in patches:
            if not all(patch_passes(p,a,x,b) for b in range(3)):
                raise ValueError(("uncovered exact point",p,a,x))
        yield (a,h,first if first>=lower else None, patches)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sparse",type=Path,help="Prepared earlier sparse-value Lean modules")
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    dest=args.output/"Dary"
    dest.mkdir(parents=True, exist_ok=True)
    old=set()
    for f in (args.sparse/"Dary").glob("SparseValues3Part*.lean"):
        old.update((3,int(j),int(n)) for j,n in re.findall(r"^theorem v_3_(\d+)_(\d+) :",f.read_text(),re.M))
    if not old:
        raise ValueError("No prior kernel values")
    order=[]
    point_total=patch_total=mass_total=0
    def emit(name,deps,lines):
        head=[*(f"import Dary.{m}" for m in deps),"","namespace Dary.Root.TernaryEndpoint.Compact",
              "open Dary.Profile Dary.Sparse Dary.CertNormalized",""]
        (dest/(name+".lean")).write_text("\n".join(head+lines+["","end Dary.Root.TernaryEndpoint.Compact",""]))
        order.append("Dary."+name)
    def nm(k):
        prefix="v_" if k in old else "compact_"
        return prefix+"_".join(map(str,k))
    all_boxes={p:list(boxes(p,p,64*p-1)) for p in range(5,24)}
    needed=set()
    for p,rectangles in all_boxes.items():
        for a,h,z,points in rectangles:
            if z is not None:
                needed.update(mass_keys(p,a,z))
            for x in points:
                for b in range(3):
                    needed.update(patch_keys(p,a,x,b))
    todo=list(needed-old)
    while todo:
        k=todo.pop()
        for child in children(*k):
            if child not in needed:
                needed.add(child)
                if child not in old:
                    todo.append(child)
    new=sorted(needed-old,key=lambda k:(k[2],k[1]))
    deps=["SparseValues3","LeafTernaryCover"]
    value_mod=None
    for index,keys in enumerate(slices(new,256)):
        claims=[]
        for key in keys:
            _,k,n=key
            if k==0:proof=f"evenCount_empty 3 (by decide) {n}"
            elif k==1:proof=f"evenCount_one 3 (by decide) {n}"
            elif n<k:proof="evenCount_past 3 (by decide) (by decide)"
            elif n<=3:proof=f"(small 3 {k} {n} (by decide) (by decide) (by decide) (by decide)).trans (by decide)"
            else:proof=f"step 3 {k} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(nm(v) for v in children(*key))+" (by rw [marks_two_groups]; decide)"
            claims.append(f"theorem {nm(key)} : evenCount 3 (by decide) {k} {n} = {profile(*key)} :=\n  {proof}")
        value_mod=f"TernaryCompactValues{index:03}"
        emit(value_mod,deps,claims)
        deps=[value_mod]
    finals=[]
    for p,rectangles in all_boxes.items():
        entries=[];keys=[]
        for a,h,z,points in rectangles:
            root=f"box_{p}_{a}_{h}"
            if z is not None:
                mass_total+=1
                mass=f"m_{p}_{a}_{z}"
                entries.append(f"private theorem {mass} : massAt (evenCount 3 (by decide)) {p} {a} {z} :=\n  mass_values "+" ".join(nm(k) for k in mass_keys(p,a,z))+" (by decide)")
            if not points and z is not None:
                proof=f"mass_rows (z:={z}) (by decide) (by decide) (by decide) {mass}"
            else:
                if a!=h:raise ValueError("point fallback requires singleton s")
                inside=[]
                if z is not None:
                    inside.append(f"(mass_between (a:={a}) (z:={z}) (l:={a+2}) (h:={z+1}) (by decide) (by decide) (by decide) (by decide) {mass})")
                for x in points:
                    patch_total+=1
                    patches=[]
                    for b in range(3):
                        patch=f"p_{p}_{a}_{x}_{b}"
                        entries.append(f"private theorem {patch} : Dary.CertLow.patch (evenCount 3 (by decide)) 3 {p} {a} {x} {b} :=\n  patch_values "+" ".join(nm(k) for k in patch_keys(p,a,x,b))+" (by decide)")
                        patches.append(f"(single {patch})")
                    inside.append(f"(single (Or.inr {joins(patches)}))")
                proof="single ("+joins(inside)+")"
            entries.append(f"theorem {root} : On (row (evenCount 3 (by decide)) {p}) {a} {h+1} :=\n  {proof}")
            keys.append(root)
            point_total+=sum(max(0,top(p,s)-s-1) for s in range(a,h+1))
        prev=[value_mod]
        # Private witnesses are used by a single following box. Never split a box.
        groups=[];part=[]
        for line in entries:
            part.append(line)
            if line.startswith("theorem box_"):
                groups.append("\n".join(part));part=[]
        for j,chunk in enumerate(slices(groups,8)):
            mod=f"TernaryCompactWidth{p}Part{j:02}"
            emit(mod,prev,chunk);prev=[mod]
        name=f"TernaryCompactWidth{p}"
        emit(name,prev,[f"theorem width_{p} : On (row (evenCount 3 (by decide)) {p}) {p} {64*p} :=\n  {joins(keys)}"])
        finals.append(name)
    decl=["theorem rows : On (fun p => On (row (evenCount 3 (by decide)) p) p (64*p)) 5 24 :=",
          "  "+joins([f"(single width_{p})" for p in range(5,24)])]
    emit("TernaryCompactAll",finals,decl)
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(json.dumps(dict(pairs=point_total,mass=mass_total,patches=patch_total,new_profile_values=len(new),modules=len(order))))


if __name__=="__main__":
    main()
