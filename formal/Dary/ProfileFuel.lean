import Dary.ProfileEquations

namespace Dary.Profile

/-- Structurally recursive evaluator for proof by kernel reduction. If recursion
depth is exhausted it returns zero only in the genuinely recursive branch. -/
def evalFuel (d : Nat) : Nat → Nat → Nat → Nat
  | fuel, k, n =>
    if k = 0 then 1 else if k = 1 then n else if k > n then 0 else if n ≤ d then n.choose k else
    match fuel with
    | 0 => 0
    | fuel+1 =>
      balancedStep d k n (fun i => evalFuel d fuel i (n/d)) (fun i => evalFuel d fuel i (n/d+1))

theorem evalFuel_correct (d : Nat) (hd : 2 ≤ d) (fuel k n : Nat) (enough : n ≤ fuel) :
    evalFuel d fuel k n = evenCount d hd k n := by
  induction fuel generalizing k n with
  | zero =>
    have : n = 0 := by omega
    subst n
    rw [evalFuel, evenCount]
    simp
  | succ fuel ih =>
    rw [evalFuel, evenCount]
    by_cases h0 : k = 0
    · simp [h0]
    by_cases h1 : k = 1
    · simp [h1]
    by_cases hkn : k > n
    · simp [hkn]
    by_cases hs : n ≤ d
    · simp [hs]
    simp only [h0, h1, hkn, hs, if_false, dite_false]
    have hq := Nat.div_mul_le_self n d
    have h2 := Nat.mul_le_mul_left (n/d) hd
    have lo : n/d ≤ fuel := by omega
    have hi : n/d+1 ≤ fuel := by omega
    rw [show (fun i => evalFuel d fuel i (n/d)) = (fun i => evenCount d hd i (n/d)) from
      funext (fun i => ih i _ lo)]
    rw [show (fun i => evalFuel d fuel i (n/d+1)) = (fun i => evenCount d hd i (n/d+1)) from
      funext (fun i => ih i _ hi)]

/-- The numeric value is obtained by structural reduction on a finite tree of
calls with a fixed maximum fuel, with no reflection or oracle axiom. -/
example : evenCount 4 (by decide) 4 10 = 36 := by
  rw [← evalFuel_correct 4 (by decide) 10 4 10 (by decide)]
  decide +kernel

end Dary.Profile
