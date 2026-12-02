import Dary.RootDirectLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Dary.Root.Telescope

/-- The forward ratio in a single supported column. -/
def rate (f : Nat → ℚ) (t : Nat) : ℚ := f (t+1)/f t

def ratio (f g : Nat → ℚ) (t : Nat) : ℚ := g t/f t

def curvature (f : Nat → ℚ) (t : Nat) : ℚ :=
  f (t+1)^2-f t*f (t+2)

def mixedCurvature (f g : Nat → ℚ) (t : Nat) : ℚ :=
  2*f (t+1)*g (t+1)-f t*g (t+2)-g t*f (t+2)

def potential (f g : Nat → ℚ) (w : ℚ) (t : Nat) : ℚ :=
  rate f t*(w-ratio f g t+ratio f g (t+1))

/-- Exactly one of the three positioned slots selects the high column. -/
def oneHigh (f g : Nat → ℚ) (a b m : Nat) : ℚ :=
  g a*f b*f m+f a*g b*f m+f a*f b*g m

theorem scalar_step (f : Nat → ℚ) (t : Nat) (h0 : f t ≠ 0) (h1 : f (t+1) ≠ 0) :
    rate f t-rate f (t+1) = curvature f t/(f t*f (t+1)) := by
  unfold rate curvature
  field_simp
  <;> ring1

theorem mixed_step (f g : Nat → ℚ) (w : ℚ) (t : Nat)
    (h0 : f t ≠ 0) (h1 : f (t+1) ≠ 0) (h2 : f (t+2) ≠ 0) :
    potential f g w t-potential f g w (t+1) =
      (mixedCurvature f g t+(w-ratio f g t-ratio f g (t+1))*curvature f t)/
        (f t*f (t+1)) := by
  unfold potential rate ratio curvature mixedCurvature
  field_simp
  <;> ring1

/-- At the endpoints the normalized potentials recover the actual crossing gain. -/
theorem mixed_endpoint (f g : Nat → ℚ) (s y m : Nat)
    (hs : f s ≠ 0) (hs' : f (s+1) ≠ 0) (hy : f y ≠ 0) (hy' : f (y+1) ≠ 0)
    (hm : f m ≠ 0) :
    let w := ratio f g m+ratio f g s+ratio f g y
    oneHigh f g (s+1) y m - oneHigh f g s (y+1) m =
      f m*f s*f y*(potential f g w s-potential f g w y) := by
  dsimp [oneHigh,potential,rate,ratio]
  field_simp
  <;> ring1

/-- Telescoping using a local lower bound. The right side can itself be the
difference of contained contributions, avoiding an explicit interval sum. -/
theorem telescope_pay (a v : Nat → ℚ) {s y : Nat} (hsy : s ≤ y)
    (step : ∀ t, s ≤ t → t < y → v (t+1)-v t ≤ a t-a (t+1)) :
    v y-v s ≤ a s-a y := by
  induction y,hsy using Nat.le_induction with
  | base => simp
  | succ y hsy ih =>
    have h := ih (fun t lo hi => step t lo (by omega))
    have h' := step y hsy (by omega)
    linarith

theorem mixed_pay (f g v : Nat → ℚ) {s y m : Nat} (sy : s ≤ y) (hm : f m ≠ 0)
    (hsupp : ∀ t, s ≤ t → t ≤ y+1 → f t ≠ 0)
    (localPay : ∀ t, s ≤ t → t < y →
      v (t+1)-v t ≤ f m*f s*f y *
       ((mixedCurvature f g t+
         (ratio f g m+ratio f g s+ratio f g y-ratio f g t-ratio f g (t+1))*curvature f t)/
          (f t*f (t+1)))) :
    v y-v s ≤ oneHigh f g (s+1) y m-oneHigh f g s (y+1) m := by
  let w := ratio f g m+ratio f g s+ratio f g y
  rw [mixed_endpoint f g s y m (hsupp _ (by omega) (by omega)) (hsupp _ (by omega) (by omega))
    (hsupp _ (by omega) (by omega)) (hsupp _ (by omega) (by omega)) hm]
  change _ ≤ f m*f s*f y*(potential f g w s-potential f g w y)
  rw [mul_sub]
  apply telescope_pay (fun t => f m*f s*f y*potential f g w t) v sy
  intro t hl ht
  rw [←mul_sub,mixed_step f g w t (hsupp _ (by omega) (by omega))
    (hsupp _ (by omega) (by omega)) (hsupp _ (by omega) (by omega))]
  exact localPay t hl ht

/-- A sufficient gain for all-middle assignments with two high slots is the
same theorem with the two column functions exchanged. -/
theorem two_high_eq (f g : Nat → ℚ) (a b m : Nat) :
    f a*g b*g m+g a*f b*g m+g a*g b*f m=oneHigh g f a b m := rfl

end Dary.Root.Telescope
