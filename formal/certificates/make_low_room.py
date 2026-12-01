#!/usr/bin/env python3
"""Refine the 985 signed LOW groups to a common three-slot mass comparison.

Each group reuses the original generated roots and received arithmetic
values. Extra recurrence values and every stronger sign are proved in Lean.
"""
import argparse
from pathlib import Path
import re

from make_low import calc, children, slices


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("sparse","low","output"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    low=args.low/"Dary"
    folder=args.output/"Dary"
    folder.mkdir(parents=True,exist_ok=True)
    vals={}
    names={}
    fact=re.compile(r"^theorem ((?:v|lv)_(\d+)_(\d+)_(\d+)) : .* = (\d+) :=$",re.M)
    for inp,glob in [(args.sparse/"Dary","SparseValues*.lean"),(low,"CertLowValues*.lean")]:
        for path in sorted(inp.glob(glob)):
            for name,d,p,n,value in fact.findall(path.read_text()):
                key=tuple(map(int,[d,p,n]))
                names[key]=name
                vals[key]=int(value)
    order=[]
    def write(name,code):
        (folder/(name+".lean")).write_text(code)
        order.append("Dary."+name)
    groups=0
    for d in range(4,12):
        endpoints=[]
        extra=set()
        for path in sorted(low.glob(f"CertLowEndpoints{d}Part*.lean")):
            pattern=r"^theorem a_signed_\d+_(\d+)_(\d+)_(\d+)_(\d+)_0 :"
            for p,l,h,B in re.findall(pattern,path.read_text(),re.M):
                p,l,h,B=map(int,(p,l,h,B))
                sig=[(p,l),(p+1,l),(p,B),(p+1,B),(p,(B+d-1)//d),(p,B-2)]
                endpoints.append((p,l,h,B,sig))
                todo=[(d,k,n) for k,n in sig]
                while todo:
                    key=todo.pop()
                    if key in names or key in extra:
                        continue
                    extra.add(key);todo.extend(children(*key))
        dep=f"CertLowDegree{d}Part001"
        def emit(parts,stub,size):
            nonlocal dep
            for idx,ss in enumerate(slices(parts,size),1):
                nm=f"CertRoom{stub}{d}Part{idx:03d}"
                write(nm,"\n".join([f"import Dary.{dep}","import Dary.CertLowRoom",
                    "","namespace Dary.CertLow.Room","open Dary.Profile Dary.Sparse",*ss,"end Dary.CertLow.Room",""]))
                dep=nm
        rec=[]
        for key in sorted(extra,key=lambda k:(k[2],k[1])):
            _,k,n=key
            cs=children(*key);z=calc(*key,[vals[c] for c in cs]);vals[key]=z
            name=f"rv_{d}_{k}_{n}"; names[key]=name
            if k==0:  proof=f"evenCount_empty {d} (by decide) {n}"
            elif k==1: proof=f"evenCount_one {d} (by decide) {n}"
            elif n<k: proof=f"evenCount_past {d} (by decide) (by decide)"
            elif n<=d: proof=f"(small {d} {k} {n} (by decide) (by decide) (by decide) (by decide)).trans (by decide)"
            else: proof=f"step {d} {k} {n} (by decide) (by decide) (by decide) (by decide) "+" ".join(names[c] for c in cs)+" (by decide)"
            rec.append(f"theorem {name} : evenCount {d} (by decide) {k} {n} = {z} :=\n  {proof}\n")
        emit(rec,"Values",256)
        claims=[]
        for p,l,h,B,sig in endpoints:
            refs=[(d,k,n) for k,n in sig]
            f,g,F,G,a,m=(vals[key] for key in refs)
            den=g*F;num=G*f
            if not (g>0 and num<=2*den and (B<d*p or 4*den*a**(d-2)*m<=(2*den-num)*f**(d-1))):
                raise ValueError((d,p,l,h,B,"strong corner failed"))
            at=" ".join(f"(evenCount {d} (by decide) {k} {n})" for k,n in sig)
            proof="simp only ["+", ".join(dict.fromkeys(names[key] for key in refs))+"] <;> decide"
            claims.append(f"theorem a_strong_{d}_{p}_{l}_{h}_{B}_0 : strong (evenCount {d} (by decide)) {d} {p} {l} {B} := by\n  change values {d} {p} {B} {at}\n  {proof}\n")
        emit(claims,"Endpoints",128)
        groups+=len(claims)
        for path in [*sorted(low.glob(f"CertLowRows{d}Part*.lean")),*sorted(low.glob(f"CertLowDegree{d}Part*.lean"))]:
            lines=path.read_text().splitlines()
            code="\n".join([f"import Dary.{dep}",*lines[1:],""]).replace("namespace Dary.CertLow","namespace Dary.CertLow.Room").replace("end Dary.CertLow","end Dary.CertLow.Room").replace("a_signed_","a_strong_")
            dep=path.stem.replace("CertLow","CertRoom")
            write(dep,code)
    all_code=(low/"CertLowAll.lean").read_text().replace("CertLowDegree","CertRoomDegree").replace("namespace Dary.CertLow","namespace Dary.CertLow.Room").replace("end Dary.CertLow","end Dary.CertLow.Room").replace("all_low_corners","all_rooms")
    write("CertRoomAll",all_code)
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")
    print(f"Prepared {groups} strong endpoints in {len(order)} modules.")


if __name__=="__main__":
    main()
