import Dary.ProfileEquations
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

/-! The far-root alternative. Ratios are cleared before the comparison is
used on coefficients. A transfer that loses too many contained copies
already has an upper bound by a single even host. -/
namespace Dary.Far
open Dary.Profile

/-- Improvement of a selection of slots survives every unchanged slot.
The two natural factors allow a *relative* improvement. -/
theorem marks_extend (left right : Nat) {old new : List (Nat × Nat)}
    (h : ∀ b, left * marks old b ≤ right * marks new b)
    (middle : List (Nat × Nat)) (b : Nat) :
    left * marks (middle ++ old) b ≤ right * marks (middle ++ new) b := by
  induction middle generalizing b with
  | nil => exact h b
  | cons x xs ih =>
    cases b with
    | zero =>
      simp only [List.cons_append, marks_cons_zero, Nat.mul_left_comm left x.1,
        Nat.mul_left_comm right x.1]
      exact Nat.mul_le_mul_left _ (ih 0)
    | succ j =>
      simp only [List.cons_append, marks_cons_succ, Nat.mul_add,
        Nat.mul_left_comm left x.1, Nat.mul_left_comm left x.2,
        Nat.mul_left_comm right x.1, Nat.mul_left_comm right x.2]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

/-- Expansion on precisely two moving slots. Establishing the four
ordered scalar product inequalities suffices for any residue and any
number of intermediate slots, including repeated target shapes. -/
theorem moving_pair (left right : Nat) (a b a' b' : Nat × Nat)
    (h00 : left*(a.1*b.1) ≤ right*(a'.1*b'.1))
    (h01 : left*(a.1*b.2) ≤ right*(a'.1*b'.2))
    (h10 : left*(a.2*b.1) ≤ right*(a'.2*b'.1))
    (h11 : left*(a.2*b.2) ≤ right*(a'.2*b'.2))
    (middle : List (Nat × Nat)) (j : Nat) :
    left*marks (middle ++ [a,b]) j ≤ right*marks (middle ++ [a',b']) j := by
  apply marks_extend
  intro i
  cases i with
  | zero => simpa using h00
  | succ i =>
    cases i with
    | zero => simpa [Nat.mul_add] using Nat.add_le_add h01 h10
    | succ i =>
      cases i with
      | zero => simpa using h11
      | succ i => simp [marks_past]

/-- Per-assignment clearing of the far-diameter cutoff. Here t=d-1,
h is the target width at the smallest child, i the width at the largest,
and y the sum of all host capacities except x. -/
theorem relative_at_far (t p s x y h i : ℚ)
    (ht : 0 < t) (hp : 0 ≤ p) (hs : 0 < s) (hx : 0 < x) (hy : t*s ≤ y)
    (hh : p ≤ h) (hip : i ≤ p+1) (hix : i ≤ x)
    (cut : t*(p+1)*(s+p)+x ≤ t*p*x) :
    (y+1)*s*x ≤ y*(s+h)*(x-i) := by
  let gap := (s+h)*(x-i)-s*x
  have hg : p*x-(p+1)*(s+p) ≤ gap := by
    dsimp [gap]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hix),
      mul_nonneg (sub_nonneg.mpr hip) (add_nonneg hs.le hp)]
  have htx : x ≤ t*gap := by nlinarith only [cut, mul_le_mul_of_nonneg_left hg ht.le]
  have hg0 : 0 ≤ gap := by
    by_contra! nc
    linarith only [mul_neg_of_pos_of_neg ht nc, htx, hx]
  have hpay := mul_le_mul_of_nonneg_right hy hg0
  have hres := mul_le_mul_of_nonneg_left htx hs.le
  dsimp [gap] at hpay hres
  nlinarith only [hpay, hres]

/-- If a cloned and a deleted branch satisfy their individual counting
bounds, each old crossing allocation receives the far relative gain. -/
theorem relative_factors (s x y h i A A' B B' : ℚ)
    (hs : 0 < s) (hx : 0 < x) (hy : 0 ≤ y) (hh : 0 ≤ h) (hi : i ≤ x)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (clone : (s+h)*A ≤ s*A') (del : (x-i)*B ≤ x*B')
    (credit : (y+1)*s*x ≤ y*(s+h)*(x-i)) :
    (y+1)*(A*B) ≤ y*(A'*B') := by
  have bound := mul_le_mul clone del (mul_nonneg (sub_nonneg.mpr hi) hb)
    (le_trans (mul_nonneg (add_nonneg hs.le hh) ha) clone)
  have c := mul_le_mul_of_nonneg_right credit (mul_nonneg ha hb)
  have bc := mul_le_mul_of_nonneg_left bound hy
  apply le_of_mul_le_mul_left _ (mul_pos hs hx)
  nlinarith only [c, bc]

/-- Superadditive forward increments pay the entire cost of joining two
capacities, including the cross term y times the increment at x. -/
theorem increment_payment (F U : Nat → Nat) (hzero : F 0 = 0)
    (step : ∀ t, F (t+1) = F t + U t)
    (super : ∀ x y, U x + U y ≤ U (x+y)) (x y : Nat) :
    F x + F y + y*U x ≤ F (x+y) := by
  induction y with
  | zero => simp [hzero]
  | succ y ih =>
    change F x + F (y+1) + (y+1)*U x ≤ F ((x+y)+1)
    rw [step (x+y), step y, Nat.add_mul, Nat.one_mul]
    have h := super x y
    omega

/-- The comparison disjunction does not assume monotonicity of all elementary
balancing moves. Within is the sum of old contained counts; within' is the
corresponding sum after the move. -/
theorem transfer_or_domination (within within' crossing crossing' y U cap : Nat)
    (gain : (y+1)*crossing ≤ y*crossing')
    (cost : within ≤ within'+U) (pay : within+y*U ≤ cap) :
    within+crossing ≤ within'+crossing' ∨ within+crossing ≤ cap := by
  by_cases hm : within+crossing ≤ within'+crossing'
  · exact Or.inl hm
  · right
    have smaller : crossing' < crossing+U := by omega
    have scale := Nat.mul_le_mul_left y (Nat.le_of_lt smaller)
    rw [Nat.mul_add] at scale
    rw [Nat.add_mul, Nat.one_mul] at gain
    omega

end Dary.Far
