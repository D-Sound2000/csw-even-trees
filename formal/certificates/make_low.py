#!/usr/bin/env python3
"""Generate interval coverage and exact endpoint proofs for the finite LOW regime.

All generated numerical claims are Lean propositions. In particular, Python's
computed profile values must pass a proof of the recursive equation in Lean.
"""
import argparse
import json
import math
from collections import defaultdict
from pathlib import Path
import re

from make_corners import joins


def keys(d, p, l, h, b, kind, residue=0):
    if kind == "growth":
        return {(d,p,h), (d,p,h+1), (d,p+1,b), (d,p+1,b-1)}
    if kind == "signed":
        return {(d,p+1,l), (d,p,b), (d,p+1,b), (d,p,l),
                (d,p,(b+d-1)//d), (d,p+1,b-2)}
    if kind == "patch":
        return {(d,k,n) for k in (p,p+1,d*p+residue) for n in (l,l+1,b-1,b)}
    raise ValueError(kind)


def children(d,k,n):
    if k <= 1 or n < k or n <= d:
        return []
    q, p = n//d, k//d
    return [(d,t,m) for t in (k,p,p+1) for m in (q,q+1)]


def calc(d,k,n,v):
    if k == 0:
        return 1
    if k == 1:
        return n
    if n < k:
        return 0
    if n <= d:
        return math.comb(n,k)
    a,b,c,e,f,g=v
    r, digit=n%d, k%d
    z=d-r
    return z*a+r*b+sum(math.comb(z,i)*math.comb(r,digit-i)*
        c**(z-i)*f**i*e**(r-digit+i)*g**(digit-i)
        for i in range(max(0,digit-r),min(digit,z)+1))


def slices(seq, size):
    return (seq[i:i+size] for i in range(0,len(seq),size))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive",type=Path)
    ap.add_argument("prior",type=Path,help="Generated Lean sources for the compiled sparse values")
    ap.add_argument("output",type=Path)
    opt=ap.parse_args()
    folder=opt.output/"Dary"
    folder.mkdir(parents=True,exist_ok=True)
    values={}
    old=set()
    for file in (opt.prior / "Dary").glob("SparseValues*.lean"):
        for i,j,n,v in re.findall(r"^theorem v_(\d+)_(\d+)_(\d+) : .* = (\d+) :=$",file.read_text(),re.M):
            key=(int(i),int(j),int(n))
            if key in old:
                raise ValueError(f"repeated key {key}")
            old.add(key)
            values[key]=int(v)

    def name(k):
        return ("v_" if k in old else "lv_")+"_".join(map(str,k))

    records=json.loads(opt.archive.read_text())
    order=[]
    stats={}
    for d in range(4,12):
        group=[r for r in records if r[0]==d]
        tasks={}
        roots=set()
        def register(p,l,h,B,kind,b=0):
            ident="a_"+"_".join(map(str,[kind,d,p,l,h,B,b]))
            used=keys(d,p,l,h,B,kind,b)
            roots.update(used)
            tasks[ident]=(p,l,h,B,kind,b,used)
            return ident
        facts=[]
        bands=defaultdict(list)
        for _,p,l,h,A,M,T,tag,parts in group:
            cert=f"lowRows_{d}_{p}_{l}_{h}"
            bands[p].append(cert)
            f=["", f"theorem {cert} : CertNormalized.On (row (evenCount {d} (by decide)) {d} {p}) {l} {h+1} := by",
               f"  apply coverRows (a:={T}) (by decide)"]
            if T<=M:
                right=register(p,l,h,T,"growth")
                f.append(f"  · exact Or.inr ⟨by decide,{right}⟩")
            else:
                f.append("  · exact Or.inl (by decide)")
            terms=[]
            parts=parts if parts is not None else ([[tag,A,T-1]] if A<T and A<=M else [])
            for method,x,y in parts:
                if method=="patch":
                    if l!=h:
                        raise ValueError("A patch requires a single host-size row")
                    for n in range(x,y+1):
                        pts=[f"(CertNormalized.single {register(p,l,h,n,'patch',b)})" for b in range(d)]
                        terms.append("(patchSingleton "+joins(pts)+")")
                elif method in ("free","paid"):
                    terms.append("(signedSegment (lo := "+str(x)+") "+register(p,l,h,y,"signed")+")")
                else:
                    raise ValueError(method)
            f.append("  · exact "+(joins(terms) if terms else "empty (by decide)"))
            facts.append("\n".join(f))

        extras=set()
        pending=list(roots)
        while pending:
            key=pending.pop()
            if key in extras or key in old:
                continue
            extras.add(key)
            pending.extend(children(*key))
        new=sorted(extras,key=lambda k: (k[2],k[1]))
        def emit(parts,filename,dep,chunk=128):
            for idx,block in enumerate(slices(parts,chunk),1):
                nm=f"CertLow{filename}{d}Part{idx:03d}"
                path=folder/(nm+".lean")
                code=[*(f"import Dary.{i}" for i in dep),
                      "","namespace Dary.CertLow", "open Dary.Profile Dary.Sparse", *block, "end Dary.CertLow"]
                path.write_text("\n".join(code)+"\n")
                order.append("Dary."+nm)
                dep=[nm]
            return dep
        valparts=[]
        for key in new:
            _,k,n=key
            cs=children(*key)
            z=calc(*key,[values[c] for c in cs])
            values[key]=z
            if k==0: proof=f"evenCount_empty {d} (by decide) {n}"
            elif k==1: proof=f"evenCount_one {d} (by decide) {n}"
            elif n<k: proof=f"evenCount_past {d} (by decide) (by decide)"
            elif n<=d: proof=f"(small {d} {k} {n} (by decide) (by decide) (by decide) (by decide)).trans (by decide)"
            else: proof=f"step {d} {k} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(map(name,cs))+" (by decide)"
            valparts.append(f"theorem {name(key)} : evenCount {d} (by decide) {k} {n} = {z} :=\n  {proof}\n")
        deps=emit(valparts,"Values",[f"SparseValues{d}","CertLow"],256)
        claims=[]
        for id,(p,l,h,B,kind,b,refs) in tasks.items():
            def at(k,n):
                return f"(evenCount {d} (by decide) {k} {n})"
            if kind=="growth":
                stmt=f"growth (evenCount {d} (by decide)) {d} {p} {l} {h} {B}"
                flat=f"growthValues {(d-1)*l} {at(p,h)} {at(p,h+1)} {at(p+1,B-1)} {at(p+1,B)}"
            elif kind=="signed":
                stmt=f"signed (evenCount {d} (by decide)) {d} {p} {l} {B}"
                flat=f"signedValues {d} {p} {B} {at(p,l)} {at(p+1,l)} {at(p,B)} {at(p+1,B)} {at(p,(B+d-1)//d)} {at(p+1,B-2)}"
            else:
                stmt=f"patch (evenCount {d} (by decide)) {d} {p} {l} {B} {b}"
                ns=[l,B,l+1,B-1]
                pairs=" ".join(f"({at(p,n)}, {at(p+1,n)})" for n in ns)
                contained=" ".join(at(d*p+b,n) for n in ns)
                flat=f"patchValues {d} {b} {pairs} {contained}"
            simp=", ".join(name(key) for key in sorted(refs))
            claims.append(f"theorem {id} : {stmt} := by\n  change {flat}\n  simp only [{simp}] <;> decide\n")
        deps=emit(claims,"Endpoints",deps)
        deps=emit(facts,"Rows",deps,64)
        digits=[]
        for p,rows in bands.items():
            digits.append(f"theorem column_{d}_{p} : column {d} {p} := by\n  intro hd\n  exact {joins(rows)}")
        digits.append(f"theorem degree_{d} : degree {d} :=\n  "+joins([f"(CertNormalized.single column_{d}_{p})" for p in bands]))
        # joins uses unqualified 'join'; open that lemma only, leaving the local predicates distinct.
        deps=emit(digits,"Degree",deps,256)
        for path in folder.glob(f"CertLow*{d}Part*.lean"):
            code=path.read_text().replace("open Dary.Profile Dary.Sparse","open Dary.Profile Dary.Sparse\nopen Dary.CertNormalized (join)")
            path.write_text(code)
        stats[d]=dict(rectangles=len(group),values=len(new),endpoints=len(claims),rootInputs=len(roots))
    imports=[f"import Dary.CertLowDegree{d}Part001" for d in range(4,12)]
    final=imports+["","namespace Dary.CertLow","open Dary.CertNormalized (join single)","",
        "theorem degrees : CertNormalized.On degree 4 12 :=", "  "+joins([f"(single degree_{d})" for d in range(4,12)]),
        "", "theorem all_low_corners {d p s x : Nat} (dlo : 4 ≤ d) (dhi : d ≤ 11)",
        "    (pl : 3 ≤ p) (ph : p < d*CertNormalized.digitLo d) (sl : p ≤ s) (sh : s < 24*p)",
        "    (xl : s+2 ≤ x) (xh : x ≤ top d p s) :",
        "    corner (Profile.evenCount d (by omega)) d p s x :=",
        "  degrees d dlo (by omega) p pl ph (by omega) s sl sh x xl xh","", "end Dary.CertLow"]
    (folder/"CertLowAll.lean").write_text("\n".join(final)+"\n")
    order.append("Dary.CertLowAll")
    (opt.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(json.dumps(stats))


if __name__=="__main__":
    main()
