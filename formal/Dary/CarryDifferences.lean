import Dary.CarryNonstar

namespace Dary.Carry
open Dary.Profile

/-- Bit-indexed child values in the linear polynomial for two adjacent widths. -/
def slot (x : ℚ×ℚ) (i : Bool) := if i then x.2 else x.1

theorem quadratic_marks (xs : List (ℚ×ℚ)) (c : ℕ) (z : ℚ×ℚ) :
    bilinear (signedMarks xs) c z z =
    weightedQuad (rationalMarks xs) c (fun k => conv k (slot z) (slot z)) := by
  rcases c with _ | (_ | j)
  · simp only [Nat.cast_zero,bilinear,zero_sub,weightedQuad,conv,pairs,slot,
      Bool.false_eq_true,if_false]
    have hz : signedMarks xs 0 = rationalMarks xs 0 := signedMarks_nat xs 0
    rw [hz, signedMarks_neg xs (by decide : (-1:ℤ)<0), signedMarks_neg xs (by decide : (-2:ℤ)<0)]
    ring1
  · simp only [Nat.zero_add,Nat.cast_one,bilinear,sub_self,weightedQuad,conv,pairs,slot,
      Bool.false_eq_true,if_false,if_true]
    have ho : signedMarks xs 1=rationalMarks xs 1 := signedMarks_nat xs 1
    have hz : signedMarks xs 0=rationalMarks xs 0 := signedMarks_nat xs 0
    rw [ho,hz, signedMarks_neg xs (by decide : (1-2:ℤ)<0)]
    ring1
  · simp only [bilinear, Nat.cast_succ,add_sub_cancel_right]
    rw [show (j:ℤ)+1+1-2=j by omega]
    have h₀ : signedMarks xs (j:ℤ) = _ := signedMarks_nat xs j
    have h₁ : signedMarks xs ((j:ℤ)+1) = _ := signedMarks_nat xs (j+1)
    have h₂ : signedMarks xs ((j:ℤ)+1+1) = _ := signedMarks_nat xs (j+2)
    rw [h₀,h₁,h₂]
    simp only [weightedQuad,conv,pairs,slot,Bool.false_eq_true,if_false,if_true]
    ring1

theorem noncarry_second (L B : ℚ) (xs : List (ℚ×ℚ)) (c : ℕ) (x y : ℚ×ℚ) :
    (noncarryWindow L B (noncarryCross (signedMarks xs) c x y)).second =
    weightedQuad (rationalMarks xs) c
       (fun k => conv k (slot (y.1-x.1,y.2-x.2)) (slot (y.1-x.1,y.2-x.2))) := by
  rw [←quadratic_marks]
  simp only [noncarryWindow,Window.second,Window.fwd,Window.back,noncarryCross,bilinear]
  ring1

theorem carry_second (n c : ℕ) (a f g : Window) :
    (carryWindow (n+1) a (profWindow (n+1) c f g)).second =
    a.second + oneSlot n c f.now g.now f.second g.second := by
  rw [profWindow_eq_oneSlot]
  simp only [carryWindow,Window.second,Window.fwd,Window.back]
  rw [oneSlot_sub,oneSlot_sub,oneSlot_sub]
  ring1

/-- Exact one-slot recursion for the curvature of a balanced target column
at every host carry and all target digits including the top endpoint. -/
theorem countWindow_second_carry {d : ℕ} (hd : 2≤d) (p c n : ℕ) (hc : c≤d)
    (hw : 2≤d*p+c) :
    let F:=evenCount d hd
    (countWindow d hd (d*p+c) (d*(n+1))).second =
      (countWindow d hd (d*p+c) (n+1)).second +
      oneSlot (d-1) c (F p (n+1)) (F (p+1) (n+1))
        (countWindow d hd p (n+1)).second (countWindow d hd (p+1) (n+1)).second := by
  dsimp only
  rw [countWindow_carry hd p c n hc hw]
  have de : d=d-1+1 := by omega
  have H := carry_second (d-1) c
    (countWindow d hd (d*p+c) (n+1))
    (countWindow d hd p (n+1)) (countWindow d hd (p+1) (n+1))
  rw [←Nat.cast_add_one,←de] at H
  exact H

/-- Exact two-slot recursion for curvature off a carry. -/
theorem countWindow_second_noncarry {d : ℕ} (hd : 2≤d) (p c a b q : ℕ) (he : d=a+b+2)
    (hc : c≤d) (hw : 2≤d*p+c) :
    let C := evenCount d hd
    let xs := List.replicate a q ++ List.replicate b (q+1)
    let diff : Bool → ℚ := fun i => (countWindow d hd (if i then p+1 else p) q).fwd
    (countWindow d hd (d*p+c) (d*q+(b+1))).second =
      weightedQuad (rationalMarks (xs.map (rationalState C p))) c (fun k => conv k diff diff) := by
  dsimp only
  rw [countWindow_noncarry hd p c a b q he hc hw,noncarry_second]
  congr 2

end Dary.Carry
