#!/usr/bin/env python3
"""Emit a kernel-verified table and finite ternary root-transfer tests."""
import argparse
from pathlib import Path

from make_corners import joins
from third_data import profile


def table_tree(width, lo, hi):
    if hi == lo + 1:
        return f"(.value {profile(3, width, lo)})"
    split = (lo + hi) // 2
    return f"(.branch {split} {table_tree(width, lo, split)} {table_tree(width, split, hi)})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    dest = args.output / "Dary"
    dest.mkdir(parents=True, exist_ok=True)
    order = []

    def emit(name, deps, lines):
        header = [*(f"import Dary.{m}" for m in deps), "", "namespace Dary.Root.Triple.FiniteSeed",
                  "open Dary.CertNormalized (On join single)", "set_option maxRecDepth 8192", "set_option maxHeartbeats 3200000", ""]
        (dest / (name + ".lean")).write_text("\n".join(header + lines + ["", "end Dary.Root.Triple.FiniteSeed", ""]))
        order.append("Dary." + name)

    data = []
    for k in range(2, 10):
        data.append(f"private def width{k} : NatTable :=\n  {table_tree(k, 0, 514)}")
    data += ["", "def witness : Nat → Nat → Nat", "  | 0, _ => 1", "  | 1, n => n"]
    data += [f"  | {k}, n => width{k}.lookup n" for k in range(2, 10)]
    data += ["  | _, _ => 0", "",
             "def validRow (n : Nat) : Bool := intervalTest (fun k => witness k n == tableRec witness k n) 0 10",
             "def testedRow (s : Nat) : Bool := intervalTest",
             "  (fun x => intervalTest (tablePatch witness 2 s x) 1 3) (s+2) (s+2)"]
    emit("TernarySeedData", ["LeafFiniteTable"], data)

    count_blocks = []
    for p, lo in enumerate(range(0, 514, 32)):
        hi = min(lo + 32, 514)
        count_blocks.append(f"valid_{p}")
        text = [f"theorem valid_{p} : On (fun n => validRow n=true) {lo} {hi} := by",
                "  intro n a b",
                f"  exact interval_sound (f:=validRow) (s:={lo}) (len:={hi-lo}) (by decide) a b"]
        emit(f"TernarySeedValid{p:02}", ["TernarySeedData"], text)

    valid_mods = [m[5:] for m in order if m.startswith("Dary.TernarySeedValid")]
    text = [f"private theorem valid : On (fun n => validRow n=true) 0 514 := {joins(count_blocks)}",
            "theorem certified_table : ∀ n, n≤513 → ∀ k, k≤9 → witness k n=Profile.evenCount 3 (by decide) k n := by",
            "  apply table_sound",
            "  intro n nN k kK",
            "  have row := valid n (by omega) (by omega)",
            "  exact eq_of_beq (interval_sound (f:=fun k => witness k n == tableRec witness k n) row (by omega) (by omega : k<0+10))"]
    emit("TernarySeedTable", valid_mods, text)
    gain_blocks = []
    gain_mods = []
    for p, lo in enumerate(range(2, 256, 4)):
        hi = min(lo + 4, 256)
        gain_blocks.append(f"root_{p}")
        mod = f"TernarySeedRoot{p:02}"
        gain_mods.append(mod)
        text = []
        keys = []
        for fixed_s in range(lo, hi):
            row_name = f"point_{fixed_s}"
            row_keys = []
            for index, start in enumerate(range(fixed_s+2, 2*fixed_s+4, 24)):
                stop = min(start+24, 2*fixed_s+4)
                key = f"sub_{fixed_s}_{index}"
                row_keys.append(key)
                text += [f"private theorem {key} : On (fun x => intervalTest (tablePatch witness 2 {fixed_s} x) 1 3=true) {start} {stop} := by",
                         "  intro x a b",
                         f"  exact interval_sound (f:=fun x => intervalTest (tablePatch witness 2 {fixed_s} x) 1 3) (s:={start}) (len:={stop-start}) (by decide) a b"]
            text += [f"private theorem {row_name} : On (fun x => intervalTest (tablePatch witness 2 {fixed_s} x) 1 3=true) {fixed_s+2} {2*fixed_s+4} := {joins(row_keys)}"]
            keys.append(f"(single {row_name})")
        text += [f"theorem root_{p} : On (fun s => On (fun x => intervalTest (tablePatch witness 2 s x) 1 3=true) (s+2) (2*s+4)) {lo} {hi} := {joins(keys)}"]
        emit(mod, ["TernarySeedData"], text)

    text = [f"private theorem roots : On (fun s => On (fun x => intervalTest (tablePatch witness 2 s x) 1 3=true) (s+2) (2*s+4)) 2 256 := {joins(gain_blocks)}",
            "theorem cells {s x : Nat} (sl : 2≤s) (sh : s<256) (gap : s+2≤x) (near : x≤2*s+3) :",
            "    Dary.CertThird.cell 3 s x := by",
            "  apply patched_three witness gap (by omega) certified_table",
            "  exact roots s sl sh x gap (by omega)"]
    emit("TernarySeedAll", ["TernarySeedTable", *gain_mods], text)
    (args.output / "module-order.txt").write_text("\n".join(order) + "\n")


if __name__ == "__main__":
    main()
