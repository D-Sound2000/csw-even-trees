import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace Dary.SparseTP

private theorem two_linear_succ (j : Nat) : 2 * (j+1) ≤ 2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ (2 : Nat) (j+1)]
    omega

theorem quadratic_cutoff_constant (j : Nat) : j*j+1 ≤ 2^j+j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have lin : 2*j ≤ 2^j := by
      cases j with
      | zero => decide
      | succ a => exact two_linear_succ a
    rw [pow_succ]
    nlinarith

/-- Clear the positive deletion denominator. The scalar budget applies equally
to the weak branch with zero penalty and to the weighted branch. -/
theorem cleared (n j t pen f g fp gp : ℚ)
    (hn : 0 ≤ n) (ht : 0 < t) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (delete : t*fp ≤ (n+1)*f) (clone : (n+j+1)*g ≤ n*gp)
    (budget : pen*t + n*(n+1) ≤ t*(n+j+1)) :
    pen*f*g + n*g*fp ≤ n*f*gp := by
  have hscaled : t*(pen*f*g+n*g*fp) ≤ t*(n*f*gp) := by
    calc
      _ = pen*t*(f*g) + (n*g)*(t*fp) := by ring1
      _ ≤ pen*t*(f*g) + (n*g)*((n+1)*f) :=
        add_le_add_left (mul_le_mul_of_nonneg_left delete (mul_nonneg hn hg)) _
      _ = (pen*t+n*(n+1))*(f*g) := by ring1
      _ ≤ (t*(n+j+1))*(f*g) :=
        mul_le_mul_of_nonneg_right budget (mul_nonneg hf hg)
      _ = (t*f)*((n+j+1)*g) := by ring1
      _ ≤ (t*f)*(n*gp) := mul_le_mul_of_nonneg_left clone (mul_nonneg ht.le hf)
      _ = t*(n*f*gp) := by ring1
  by_contra! bad
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left bad ht)

theorem strong_budget (n j K : ℚ) (hn : j^2 ≤ n)
    (hK : 1 ≤ K) (hp : j^2-j+1 ≤ K) :
    n+1-j ≤ K*(n+1-j^2) := by
  have h := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hn)
  nlinarith only [h, hp]

end Dary.SparseTP
