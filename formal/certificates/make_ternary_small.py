#!/usr/bin/env python3
"""Emit the p=3,4 ternary comparable-capacity certificate below s=256."""
import argparse
import json
from pathlib import Path
import re

from make_corners import joins
from make_low import children, slices
from make_ternary_compact import top, mass_keys, mass_passes
from third_data import profile


def F(i,n): return profile(3,i,n)
def U(i,n): return F(i,n+1)-F(i,n)


def floor(p,a,A,l,h):
    f,g=p,p+1
    v,w=l-1,h-1
    return (U(f,a)*F(f,v)-F(f,A)*U(f,w),
            U(f,a)*F(g,v)+U(g,a)*F(f,v)-F(f,A)*U(g,w)-F(g,A)*U(f,w),
            U(g,a)*F(g,v)-F(g,A)*U(g,w))


def board_nodes(p):
    def visit(a,A,l,h):
        cell=(p,a,A,l,h)
        if l>top(p,A) or h<a+2:
            yield cell,"empty",()
            return
        if mass_passes(p,a,h):
            yield cell,"mass",()
            return
        d=floor(*cell)
        if min(d)>=0 and all(U(3*p+b,h-1)<=U(3*p+b,a)+F(p,a)*d[b]+
                                (F(p+1,a)*d[b-1] if b else 0) for b in range(3)):
            yield cell,"pay",d
            return
        if a==A and l==h:
            raise ValueError(("unpaid",cell))
        if A-a>h-l:
            m=(a+A)//2
            yield from visit(a,m,l,h)
            yield from visit(m+1,A,l,h)
            yield cell,"split_s",((p,a,m,l,h),(p,m+1,A,l,h))
        else:
            m=(l+h)//2
            yield from visit(a,A,l,m)
            yield from visit(a,A,m+1,h)
            yield cell,"split_x",((p,a,A,l,m),(p,a,A,m+1,h))
    yield from visit(p,255,p+2,top(p,255))


def keys_for_pay(cell):
    p,a,A,l,h=cell
    for i in (p,p+1):
        for n in (a,a+1,A,l-1,h-1,h):
            yield (3,i,n)
    for b in range(3):
        for n in (a,a+1,h-1,h):
            yield (3,3*p+b,n)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sparse",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    dest=args.output/"Dary"
    dest.mkdir(parents=True, exist_ok=True)
    nodes={p:list(board_nodes(p)) for p in (3,4)}
    old=set()
    for f in (args.sparse/"Dary").glob("SparseValues3Part*.lean"):
        old.update((3,int(i),int(n)) for i,n in re.findall(r"^theorem v_3_(\d+)_(\d+) :",f.read_text(),re.M))
    if not old:raise ValueError("No prior sparse kernel values")
    need=set()
    for ns in nodes.values():
        for cell,method,_ in ns:
            p,a,A,l,h=cell
            if method=="mass":need.update(mass_keys(p,a,h))
            if method=="pay":need.update(keys_for_pay(cell))
    todo=list(need-old)
    while todo:
        for c in children(*todo.pop()):
            if c not in need:
                need.add(c)
                if c not in old:todo.append(c)
    order=[]
    def emit(name,deps,lines):
        header=[*(f"import Dary.{m}" for m in deps),"","namespace Dary.Root.TernaryEndpoint.Small",
                "open Dary.Profile Dary.Sparse Dary.CertNormalized Dary.Carry",""]
        (dest/(name+".lean")).write_text("\n".join(header+lines+["","end Dary.Root.TernaryEndpoint.Small",""]))
        order.append("Dary."+name)
    def val(i,n):
        return ("v_" if (3,i,n) in old else "smallval_")+f"3_{i}_{n}"
    def amt(i,n):return f"(amount (n:={n}) {val(i,n)} {val(i,n+1)})"
    def pair(i,n):return f"(packed (n:={n}) {val(i,n)} {val(i+1,n)})"
    def delta(i,n):return f"(packed_inc (n:={n}) {amt(i,n)} {amt(i+1,n)})"
    new=sorted(need-old,key=lambda t:(t[2],t[1]))
    prev=["SparseValues3","LeafTernaryBoxes"]
    for idx,chunk in enumerate(slices(new,256)):
        entries=[]
        for _,k,n in chunk:
            if k==0:proof=f"evenCount_empty 3 (by decide) {n}"
            elif k==1:proof=f"evenCount_one 3 (by decide) {n}"
            elif n<k:proof="evenCount_past 3 (by decide) (by decide)"
            elif n<=3:proof=f"(small 3 {k} {n} (by decide) (by decide) (by decide) (by decide)).trans (by decide)"
            else:proof=f"step 3 {k} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(val(i,t) for _,i,t in children(3,k,n))+" (by rw [marks_two_groups]; decide)"
            entries.append(f"theorem {val(k,n)} : evenCount 3 (by decide) {k} {n} = {F(k,n)} :=\n  {proof}")
        m=f"TernarySmallValues{idx:03}";emit(m,prev,entries);prev=[m]
    value_mod=prev
    def name(cell):return "b_"+"_".join(map(str,cell))
    finals=[]
    summary={}
    for p,ns in nodes.items():
        entries=[]
        for cell,method,params in ns:
            _,a,A,l,h=cell
            claim=f"theorem {name(cell)} : board {p} {a} {A} {l} {h} :="
            if method=="empty":proof="no_board (by decide)"
            elif method=="mass":
                facts=" ".join(val(k,n) for _,k,n in mass_keys(p,a,h))
                proof=f"mass_board (by decide) (by decide) (mass_values {facts} (by decide))"
            elif method=="pay":
                d=f"⟨{params[0]},{params[1]},{params[2]}⟩"
                floor_rewrites=[delta(p,a),pair(p,l-1),pair(p,A),delta(p,h-1)]
                pay=[]
                for b in range(3):
                    k=3*p+b
                    pay.append(f"(single (P:=fun b=>boxPay {d} (Dary.CertLow.pair (evenCount 3 (by decide)) {p} {a}) b (increment (evenCount 3 (by decide)) (3*{p}+b) {a}) (increment (evenCount 3 (by decide)) (3*{p}+b) ({h}-1))) (a:={b}) (by dsimp only; rw [{pair(p,a)}, {amt(k,a)}, {amt(k,h-1)}]; decide))")
                proof="by\n  apply numeric_board "+d+"\n  constructor\n  · rw ["+", ".join(floor_rewrites)+"]; decide\n  · exact "+joins(pay)
            else:
                proof=f"{method} {name(params[0])} {name(params[1])}"
            entries.append(claim+"\n  "+proof)
        prev=value_mod
        for idx,chunk in enumerate(slices(entries,32)):
            mod=f"TernarySmallWidth{p}Part{idx:03}"
            emit(mod,prev,chunk);prev=[mod]
        summary[p]={m:sum(t[1]==m for t in ns) for m in ("mass","pay")}
        finals+=prev
    lines=["theorem rows {p s x : Nat} (lo : 3≤p) (hi : p≤4) (ps : p≤s) (sh : s<256)",
           "    (gap : s+2≤x) (near : x≤top p s) : good (evenCount 3 (by decide)) p s x := by",
           "  rcases (show p=3 ∨ p=4 by omega) with rfl|rfl"]
    for p in (3,4):
        end=top(p,255)
        lines += [f"  · apply {name((p,p,255,p+2,end))} s ps (by omega) x (by omega) _ gap near",
                  f"    exact near.trans ((top_mono {p} (by omega : s≤255)).trans (by decide))"]
    emit("TernarySmallAll",finals,lines)
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(json.dumps(dict(boards=summary,values=len(new),modules=len(order))))


if __name__=="__main__":main()
