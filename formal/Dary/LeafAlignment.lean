import Dary.CarryConvex
import Mathlib.Tactic.SplitIfs

namespace Dary.Carry

/-- In the no-carry case the high slots of the two addends can be chosen
disjoint. At a carry one overlapping high slot loses one; its resulting
capacity dominates the original capacity in that slot for either addend. -/
inductive SiblingAlignment : List Nat → List Nat → List Nat → Prop
  | add (xs : List (Nat × Nat)) (nonempty : xs ≠ []) :
    SiblingAlignment (xs.map Prod.fst) (xs.map Prod.snd) (xs.map fun z => z.1+z.2)
  | carry (x y z : Nat) (hx : x ≤ z) (hy : y ≤ z) (xs : List (Nat × Nat)) (nonempty : xs ≠ []) :
    SiblingAlignment (x :: xs.map Prod.fst) (y :: xs.map Prod.snd) (z :: xs.map fun u => u.1+u.2)

private theorem count_reps (a b r : Nat) :
    (List.replicate r a).count b = if a = b then r else 0 := by
  simp only [List.count_replicate, beq_iff_eq]

private theorem count_head (a b : Nat) (xs : List Nat) :
    (a::xs).count b = (if a=b then 1 else 0)+xs.count b := by
  by_cases h : a = b <;> simp [h,List.count_cons,Nat.add_comm]

theorem align_siblings {d : Nat} (hd : 3 ≤ d) (a b : Nat) :
    ∃ xs ys zs : List Nat, (siblings d a).Perm xs ∧ (siblings d b).Perm ys ∧
      (siblings d (a+b)).Perm zs ∧ SiblingAlignment xs ys zs := by
  let A := a / d
  let B := b / d
  let r := a % d
  let s := b % d
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hs : s < d := Nat.mod_lt _ (by omega)
  have hdecomp : a+b = d*(A+B)+(r+s) := by
    have ha := Nat.mod_add_div a d
    have hb := Nat.mod_add_div b d
    dsimp only [A,B,r,s]
    rw [Nat.mul_add]
    omega
  by_cases h : r+s<d
  · have hq := quotient_remainder d (A+B) (r+s) (by omega) h
    rw [← hdecomp] at hq
    let L : List (Nat×Nat) := List.replicate (d-1-r-s) (A,B) ++
      List.replicate r (A+1,B) ++ List.replicate s (A,B+1)
    have hn : L ≠ [] := by
      intro he
      have hh := congrArg List.length he
      simp [L] at hh
      omega
    refine ⟨_,_,_,?_,?_,?_,SiblingAlignment.add L hn⟩
    all_goals
      apply List.perm_iff_count.mpr
      intro t
      simp only [siblings,L,List.map_append,List.map_replicate,List.count_append,count_reps,hq.1,hq.2]
      simp only [A,B,r,s] at *
      split_ifs <;> omega
  · have h1 : r+s-d < d := by omega
    have hcarry : a+b=d*(A+B+1)+(r+s-d) := by
      rw [hdecomp,Nat.mul_succ]
      omega
    have hq := quotient_remainder d (A+B+1) (r+s-d) (by omega) h1
    rw [← hcarry] at hq
    let L : List (Nat×Nat) := List.replicate (d-1-s) (A+1,B) ++
      List.replicate (d-1-r) (A,B+1) ++ List.replicate (r+s-d) (A+1,B+1)
    have hn : L ≠ [] := by
      intro he
      have hh := congrArg List.length he
      simp [L] at hh
      omega
    refine ⟨_,_,_,?_,?_,?_,SiblingAlignment.carry (A+1) (B+1) (A+B+1)
      (Nat.add_le_add_right (Nat.le_add_right _ _) _) (Nat.add_le_add_right (Nat.le_add_left _ _) _) L hn⟩
    all_goals
      apply List.perm_iff_count.mpr
      intro t
      simp only [siblings,L,List.map_append,List.map_replicate,List.count_append,count_reps,
        count_head,hq.1,hq.2]
      simp only [A,B,r,s] at *
      split_ifs <;> omega

end Dary.Carry
