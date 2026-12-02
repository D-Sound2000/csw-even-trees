#!/usr/bin/env python3
"""Generate the bounded comparison for the complete third target-width block."""
import argparse
import json
from collections import defaultdict
from pathlib import Path
from make_corners import joins
from make_low import children, slices
from third_data import profile,rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    dest=args.output/"Dary"
    dest.mkdir(parents=True,exist_ok=True)
    allrows=list(rows())
    order=[]
    totalvalues=0
    for d in range(4,61):
        rect=[(s,lo,hi,h,bmax) for dd,s,lo,hi,h,bmax in allrows if dd==d]
        need=set()
        for s,lo,hi,h,bmax in rect:
            for x in range(lo,hi+1):
                need.update((d,j,n) for j in (2,3) for n in (s,x,s+1,x-1))
            for b in range(1,bmax+1):
                need.update((d,2*d+b,n) for n in (s,hi,s+1,hi-1))
        todo=list(need)
        while todo:
            k=todo.pop()
            for child in children(*k):
                if child not in need:
                    need.add(child);todo.append(child)
        nm=lambda k:"tval_"+"_".join(map(str,k))
        deps=["CertThird","SparseBase"]
        def emit(stem, entries, limit):
            nonlocal deps
            for idx,data in enumerate(slices(entries,limit),1):
                module=f"CertThird{stem}{d}Part{idx:03d}"
                contents=[*(f"import Dary.{n}" for n in deps),"",
                    "namespace Dary.CertThird","open Dary.Profile Dary.Sparse",
                    "open Dary.CertNormalized (single join)","",*data,"","end Dary.CertThird"]
                (dest/(module+".lean")).write_text("\n".join(contents)+"\n")
                deps=[module];order.append("Dary."+module)
        valuations=[]
        for key in sorted(need,key=lambda k:(k[2],k[1])):
            _,w,n=key
            if w==0: proof=f"evenCount_empty {d} (by decide) {n}"
            elif w==1: proof=f"evenCount_one {d} (by decide) {n}"
            elif n<w: proof=f"evenCount_past {d} (by decide) (by decide)"
            elif n<=d: proof=f"(small {d} {w} {n} (by decide) (by decide) (by decide) (by decide)).trans (by rw [←factChoose_eq]; decide)"
            else: proof=f"step {d} {w} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(nm(c) for c in children(*key))+" (by rw [marks_two_groups]; decide)"
            valuations.append(f"theorem {nm(key)} : evenCount {d} (by decide) {w} {n} = {profile(*key)} :=\n  {proof}")
        emit("Values",valuations,192)
        totalvalues+=len(need)
        reports=[];rows_by_s=defaultdict(list)
        for s,lo,hi,h,bmax in rect:
            dname=f"floor_{d}_{s}_{lo}_{hi}"
            reports.append(f"private def {dname} : Root.DirectLow.Quad := ⟨{h[0]},{h[1]},{h[2]}⟩")
            rid=f"rect_{d}_{s}_{lo}_{hi}"
            rows_by_s[s].append(rid)
            floors=[]
            for x in range(lo,hi+1):
                vals=[nm((d,k,n)) for n in (s,x,s+1,x-1) for k in (2,3)]
                floors.append(f"(single (floors_from_values (F:=evenCount {d} (by decide)) (s:={s}) (x:={x}) (D:={dname}) "+" ".join(vals)+" (by decide)))")
            pays=[]
            for b in range(1,bmax+1):
                vals=[nm((d,k,s)) for k in (2,3)]+[nm((d,2*d+b,n)) for n in (s,hi,s+1,hi-1)]
                pays.append(f"(single (pays_from_values (F:=evenCount {d} (by decide)) (d:={d}) (s:={s}) (x:={hi}) (b:={b}) (D:={dname}) "+" ".join(vals)+" (by decide)))")
            reports.append(f"theorem {rid} : CertNormalized.On (cell {d} {s}) {lo} {hi+1} := by\n"+
                f"  apply rectangle {dname} (by decide) (by decide)\n  · exact {joins(floors)}\n"+
                "  · exact "+(joins(pays) if pays else "CertLow.empty (by decide)"))
        emit("Intervals",reports,16)
        columns=[]
        for s in range(2,30):
            r=rows_by_s[s]
            columns.append(f"theorem row_{d}_{s} : row {d} {s} := "+(joins(r) if r else "empty_row (by decide)"))
        columns.append(f"theorem degree_{d} : degree {d} := "+joins([f"(single row_{d}_{s})" for s in range(2,30)]))
        emit("Degree",columns,64)
    final=[*(f"import Dary.CertThirdDegree{d}Part001" for d in range(4,61)),
        "", "namespace Dary.CertThird","open Dary.Profile", "open Dary.CertNormalized (single join)",
        "theorem degrees : CertNormalized.On degree 4 61 :=", "  "+joins([f"(single degree_{d})" for d in range(4,61)]),
        "", "theorem bounded_third {d b s x : Nat} (dl : 4 ≤ d) (dh : d ≤ 60) (bl : 1 ≤ b) (bh : b ≤ d)",
        "    (sl : 2 ≤ s) (sh : s ≤ 29) (dx : d < x) (xl : s+2 ≤ x) (xh : x ≤ 2*s+3)",
        "    (mid : List Nat) (len : mid.length+2=d) (lower : ∀ v ∈ mid, s ≤ v) :",
        "    let F := evenCount d (by omega)", "    let r := CertLow.pair F 2", "    let k := 2*d+b",
        "    F k s + F k x + marks (r s :: r x :: mid.map r) b ≤",
        "      F k (s+1) + F k (x-1) + marks (r (s+1) :: r (x-1) :: mid.map r) b :=",
        "  numerical (by omega) bl bh mid len lower (degrees d dl (by omega) s sl (by omega) x (by omega) (by omega))",
        "", "end Dary.CertThird"]
    (dest/"CertThirdAll.lean").write_text("\n".join(final)+"\n")
    order.append("Dary.CertThirdAll")
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(json.dumps(dict(intervals=len(allrows),values=totalvalues,pairs=sum(h-l+1 for _,_,l,h,_,_ in allrows),
        nontrivial_residue_endpoints=sum(b for *_,b in allrows),modules=len(order))))


if __name__=="__main__":main()
