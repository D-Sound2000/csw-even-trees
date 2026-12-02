import Dary.RootThree

namespace Dary.Root.Telescope
open Carry

/-- Convolve any coefficient sequence with the positioned, unchanged rows. -/
def applyRows : List (ℚ×ℚ) → (Nat → ℚ) → Nat → ℚ
  | [], v, b => v b
  | r::xs, v, 0 => r.1*applyRows xs v 0
  | r::xs, v, b+1 => r.1*applyRows xs v (b+1)+r.2*applyRows xs v b

theorem applyRows_sub (xs : List (ℚ×ℚ)) (v w : Nat → ℚ) (b : Nat) :
    applyRows xs (fun j=>v j-w j) b = applyRows xs v b-applyRows xs w b := by
  induction xs generalizing b with
  | nil => rfl
  | cons r xs ih => cases b <;> simp [applyRows,ih] <;> ring1

theorem applyRows_mono (xs : List (ℚ×ℚ)) (hn : ∀r∈xs,0≤r.1 ∧ 0≤r.2)
    {v w : Nat → ℚ} (h : ∀j,v j≤w j) (b : Nat) : applyRows xs v b≤applyRows xs w b := by
  induction xs generalizing b with
  | nil => exact h b
  | cons r xs ih =>
    have pos := hn r (by simp)
    have rec := ih (fun r hr=>hn r (by simp [hr]))
    cases b with
    | zero => exact mul_le_mul_of_nonneg_left (rec 0) pos.1
    | succ b =>
      exact add_le_add (mul_le_mul_of_nonneg_left (rec _) pos.1) (mul_le_mul_of_nonneg_left (rec _) pos.2)

theorem applyRows_marks (xs ys : List (ℚ×ℚ)) (b : Nat) :
    applyRows xs (rationalMarks ys) b = rationalMarks (xs++ys) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [applyRows,rationalMarks,ih]

def three (f g : Nat → ℚ) (s y m : Nat) : Nat → ℚ
  | 0 => f s*f y*f m
  | 1 => oneHigh f g s y m
  | 2 => oneHigh g f s y m
  | 3 => g s*g y*g m
  | _+4 => 0

theorem three_marks (f g : Nat → ℚ) (s y m b : Nat) :
    three f g s y m b=rationalMarks [(f s,g s),(f y,g y),(f m,g m)] b := by
  rcases b with _|(_|(_|(_|b))) <;> simp [three,rationalMarks,oneHigh] <;> ring1

def scalarPotential (f : Nat → ℚ) (s y m t : Nat) := f m*f s*f y*rate f t

def mixedPotential (f g : Nat → ℚ) (s y m t : Nat) :=
  f m*f s*f y*potential f g (ratio f g m+ratio f g s+ratio f g y) t

def potential3 (f g : Nat → ℚ) (s y m t : Nat) : Nat → ℚ
  | 0 => scalarPotential f s y m t
  | 1 => mixedPotential f g s y m t
  | 2 => mixedPotential g f s y m t
  | 3 => scalarPotential g s y m t
  | _+4 => 0

def scalarTerm (f : Nat → ℚ) (s y m t : Nat) :=
  f m*f s*f y/(f t*f (t+1))*curvature f t

def mixedTerm (f g : Nat → ℚ) (s y m t : Nat) :=
  f m*f s*f y/(f t*f (t+1))*(mixedCurvature f g t+
    (ratio f g m+ratio f g s+ratio f g y-ratio f g t-ratio f g (t+1))*curvature f t)

def term3 (f g : Nat → ℚ) (s y m t : Nat) : Nat → ℚ
  | 0 => scalarTerm f s y m t
  | 1 => mixedTerm f g s y m t
  | 2 => mixedTerm g f s y m t
  | 3 => scalarTerm g s y m t
  | _+4 => 0

private theorem scalar_origin (f : Nat → ℚ) (s y m : Nat) (sp : f s≠0) (yp : f y≠0) :
    scalarPotential f s y m s-scalarPotential f s y m y =
      f (s+1)*f y*f m-f s*f (y+1)*f m := by
  unfold scalarPotential rate
  field_simp
  <;> ring1

theorem potential3_origin (f g : Nat → ℚ) {s y m : Nat} (sy : s≤y) (ms : s≤m) (my : m≤y+1)
    (pos : ∀ t, s≤t → t≤y+1 → f t≠0 ∧ g t≠0) (b : Nat) :
    potential3 f g s y m s b-potential3 f g s y m y b =
      three f g (s+1) y m b-three f g s (y+1) m b := by
  have a := pos s (by omega) (by omega)
  have a' := pos (s+1) (by omega) (by omega)
  have b' := pos y (by omega) (by omega)
  have e := pos (y+1) (by omega) (by omega)
  have p := pos m ms my
  rcases b with _|(_|(_|(_|b)))
  · exact scalar_origin f s y m a.1 b'.1
  · simpa only [potential3,mixedPotential,three,←mul_sub] using
      (mixed_endpoint f g s y m a.1 a'.1 b'.1 e.1 p.1).symm
  · simpa only [potential3,mixedPotential,three,←mul_sub] using
      (mixed_endpoint g f s y m a.2 a'.2 b'.2 e.2 p.2).symm
  · exact scalar_origin g s y m a.2 b'.2
  · rfl

private theorem scalarTerm_step (f : Nat → ℚ) (s y m t : Nat) (a : f t≠0) (b : f (t+1)≠0) :
    scalarPotential f s y m t-scalarPotential f s y m (t+1) = scalarTerm f s y m t := by
  simp only [scalarPotential,scalarTerm,←mul_sub,scalar_step _ _ a b]
  ring1

private theorem mixedTerm_step (f g : Nat → ℚ) (s y m t : Nat) (a : f t≠0) (b : f (t+1)≠0)
    (c : f (t+2)≠0) :
    mixedPotential f g s y m t-mixedPotential f g s y m (t+1) = mixedTerm f g s y m t := by
  simp only [mixedPotential,mixedTerm,←mul_sub,mixed_step _ _ _ _ a b c]
  ring1

theorem potential3_step (f g : Nat → ℚ) {s y m t : Nat} (hs : s≤t) (hy : t<y)
    (pos : ∀ u, s≤u → u≤y+1 → f u≠0 ∧ g u≠0) (b : Nat) :
    potential3 f g s y m t b-potential3 f g s y m (t+1) b=term3 f g s y m t b := by
  have a := pos t hs (by omega)
  have h := pos (t+1) (by omega) (by omega)
  have v := pos (t+2) (by omega) (by omega)
  rcases b with _|(_|(_|(_|b)))
  · exact scalarTerm_step f s y m t a.1 h.1
  · exact mixedTerm_step f g s y m t a.1 h.1 v.1
  · exact mixedTerm_step g f s y m t a.2 h.2 v.2
  · exact scalarTerm_step g s y m t a.2 h.2
  · simp [term3,potential3]

/-- A coefficientwise payment at each center covers the whole within loss,
including arbitrary real middle branches in the original root. -/
theorem all_slots_pay (f g v : Nat → ℚ) {s y m : Nat} (xs : List (ℚ×ℚ)) (b : Nat)
    (sy : s≤y) (ms : s≤m) (my : m≤y+1)
    (pos : ∀ u, s≤u → u≤y+1 → f u≠0 ∧ g u≠0)
    (localPay : ∀ t, s≤t → t<y → v (t+1)-v t≤applyRows xs (term3 f g s y m t) b) :
    v y-v s≤applyRows xs (three f g (s+1) y m) b-applyRows xs (three f g s (y+1) m) b := by
  let A := fun t=>applyRows xs (potential3 f g s y m t) b
  have H := telescope_pay A v sy (fun t hs hy=> by
    change _ ≤ applyRows xs _ b-applyRows xs _ b
    rw [←applyRows_sub]
    simpa only [potential3_step f g hs hy pos] using localPay t hs hy)
  dsimp only [A] at H
  rw [←applyRows_sub] at H ⊢
  simpa only [potential3_origin f g sy ms my pos] using H

end Dary.Root.Telescope
