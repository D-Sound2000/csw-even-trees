#!/usr/bin/env python3
"""Reuse the exact corner evidence at bounded function arguments for the finite-order replay."""
import argparse
from pathlib import Path
import re

from make_corners import joins
from make_low import slices


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("normal",type=Path)
    parser.add_argument("low",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    dest=args.output/"Dary"
    dest.mkdir(parents=True,exist_ok=True)
    order=[]
    for d in range(3,12):
        name=f"CertClipNormalized{d}"
        old=(args.normal/"Dary"/f"CertNormalized{d}.lean").read_text()
        new=old.replace("import Dary.CertNormalized","import Dary.CertBounds")
        new=new.replace("namespace Dary.CertNormalized","namespace Dary.CertNormalized.Clipped").replace("end Dary.CertNormalized","end Dary.CertNormalized.Clipped")
        def substitute(m):
            _,p=m.groups()
            return f"On (row (Dary.CertFiniteOrder.profile {d} {p} (by decide)) {d} {p})"
        new=re.sub(r"On \(row \(evenCount (\d+) \(by decide\)\) \d+ (\d+)\)", substitute,new)
        new=new.replace(" : digit ", " : Dary.CertFiniteOrder.normColumn ").replace(" : degree "," : Dary.CertFiniteOrder.normDegree ")
        (dest/(name+".lean")).write_text(new)
        order.append("Dary."+name)
    allnorm=["import Dary.CertClipNormalized"+str(d) for d in range(3,12)]
    allnorm+=["","namespace Dary.CertNormalized.Clipped","open Dary.CertFiniteOrder",
              "theorem degrees : On normDegree 3 12 :=", "  "+joins([f"(single degree_{d})" for d in range(3,12)]),
              "end Dary.CertNormalized.Clipped"]
    (dest/"CertClipNormalizedAll.lean").write_text("\n".join(allnorm)+"\n")
    order.append("Dary.CertClipNormalizedAll")
    for d in range(4,12):
        prev=f"CertLowDegree{d}Part001"
        def emit(nm,partials):
            nonlocal prev
            code=[f"import Dary.{prev}", "import Dary.CertBounds",
                  "", "namespace Dary.CertLow.Clipped", "open Dary.Profile", "open Dary.CertNormalized (join)", *partials,
                  "end Dary.CertLow.Clipped"]
            (dest/(nm+".lean")).write_text("\n".join(code)+"\n")
            prev=nm
            order.append("Dary."+nm)
        wrapped=[]
        for ep in sorted((args.low/"Dary").glob(f"CertLowEndpoints{d}Part*.lean")):
            for nm,typ,ds,ps,tail in re.findall(r"^theorem (a_\w+) : (growth|patch|signed) \(evenCount (\d+) \(by decide\)\) \d+ (\d+) (.*?) := by$", ep.read_text(), re.M):
                if int(ds)!=d: raise ValueError("inconsistent arity")
                wrapped.append(f"theorem {nm} : {typ} (CertFiniteOrder.profile {d} {ps} (by decide)) {d} {ps} {tail} := Dary.CertLow.{nm}")
        for idx,part in enumerate(slices(wrapped,64),1): emit(f"CertClipLowEndpoints{d}Part{idx:03d}",part)
        for idx,src in enumerate(sorted((args.low/"Dary").glob(f"CertLowRows{d}Part*.lean")),1):
            contents=src.read_text().split("open Dary.CertNormalized (join)\n")[1].split("end Dary.CertLow")[0]
            contents=re.sub(r"\(row \(evenCount (\d+) \(by decide\)\) \d+ (\d+)\)",lambda m:f"(row (CertFiniteOrder.profile {d} {m[2]} (by decide)) {d} {m[2]})",contents)
            emit(f"CertClipLowRows{d}Part{idx:03d}",[contents])
        col=(args.low/"Dary"/f"CertLowDegree{d}Part001.lean").read_text().split("open Dary.CertNormalized (join)\n")[1].split("end Dary.CertLow")[0]
        col=col.replace(" : column ", " : CertFiniteOrder.lowColumn ").replace(" : degree "," : CertFiniteOrder.lowDegree ")
        emit(f"CertClipLowDegree{d}",[col])
    alllow=["import Dary.CertClipLowDegree"+str(d) for d in range(4,12)]
    alllow+=["", "namespace Dary.CertLow.Clipped","open Dary.CertNormalized (join single)",
             "theorem degrees : CertNormalized.On CertFiniteOrder.lowDegree 4 12 :=",
             "  "+joins([f"(single degree_{d})" for d in range(4,12)]),"end Dary.CertLow.Clipped"]
    (dest/"CertClipLowAll.lean").write_text("\n".join(alllow)+"\n")
    order.append("Dary.CertClipLowAll")
    (args.output/"module-order.txt").write_text("\n".join(order)+"\n")


if __name__=="__main__":
    main()
