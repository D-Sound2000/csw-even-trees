import Dary.ProfileFuel

namespace Dary.Profile

/-- Local ratio and the three possible coefficients of a two-slot exchange. -/
def ratioCell (f : Nat → Nat → Nat) (j s : Nat) : Prop :=
  f (j+1) s * f j (s+1) ≤ f (j+1) (s+1) * f j s

def exchangeCell (f : Nat → Nat → Nat) (j s x : Nat) : Prop :=
  f j s*f j x ≤ f j (s+1)*f j (x-1) ∧
  f j s*f (j+1) x + f (j+1) s*f j x ≤
    f j (s+1)*f (j+1) (x-1) + f (j+1) (s+1)*f j (x-1) ∧
  f (j+1) s*f (j+1) x ≤ f (j+1) (s+1)*f (j+1) (x-1)

instance (f) (j s) : Decidable (ratioCell f j s) := by unfold ratioCell; infer_instance
instance (f) (j s x) : Decidable (exchangeCell f j s x) := by unfold exchangeCell; infer_instance

def denseSeed (d maxWidth : Nat) : Bool :=
  let f := fun i n => evalFuel d n i n
  (List.range maxWidth).all fun widthOffset =>
    let j := widthOffset + 1
    let cap := 3*(j+1)
    (List.range (cap+1)).all fun s =>
      (decide (s < cap → ratioCell f j s)) &&
      (List.range (cap+1)).all fun x => decide (s+2 ≤ x → exchangeCell f j s x)

/-- This implication decodes all integer coordinates of the bounded seed with
no assumption on a particular row or support. -/
theorem denseSeed_sound {d maxWidth : Nat} (hd : 2 ≤ d) (cert : denseSeed d maxWidth = true)
    (j s : Nat) (hj : 1 ≤ j) (hj' : j ≤ maxWidth) (hs : s ≤ 3*(j+1)) :
    (s < 3*(j+1) → ratioCell (evenCount d hd) j s) ∧
    ∀ x, s+2 ≤ x → x ≤ 3*(j+1) → exchangeCell (evenCount d hd) j s x := by
  unfold denseSeed at cert
  have hw : j-1 ∈ List.range maxWidth := List.mem_range.mpr (by omega)
  have hj0 : j - 1 + 1 = j := by omega
  have row := List.all_eq_true.mp cert (j-1) hw
  simp only [hj0] at row
  have c := List.all_eq_true.mp row s (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at c
  have hf : (fun i n => evalFuel d n i n) = evenCount d hd :=
    funext fun i => funext fun n => evalFuel_correct d hd n i n (Nat.le_refl _)
  constructor
  · rw [← hf]
    exact of_decide_eq_true c.1
  · intro x hsep hx
    rw [← hf]
    exact of_decide_eq_true (List.all_eq_true.mp c.2 x (List.mem_range.mpr (by omega))) hsep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dense_five : denseSeed 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dense_four : denseSeed 4 6 = true := by decide +kernel

end Dary.Profile
