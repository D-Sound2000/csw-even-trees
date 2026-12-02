import Dary.CarryConvex

namespace Dary.Carry
open Dary.Profile

theorem marks_chosen_positive (a b : ℕ) {x y : ℕ×ℕ} (hx : 0<x.1) (hy : 0<y.2) :
    0 < marks (List.replicate a x ++ List.replicate b y) b := by
  induction a with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,marks_replicate]
    cases y
    simpa [marks_replicate] using pow_pos hy b
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append]
    cases b with
    | zero => exact Nat.mul_pos hx ih
    | succ b => exact Nat.add_pos_left (Nat.mul_pos hx ih) _

theorem diagonal_positive {d : ℕ} (hd : 2≤d) (k : ℕ) : 0<evenCount d hd k k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk₀ : k=0
    · subst k; simp
    by_cases hk₁ : k=1
    · subst k; simp
    have hk : 2≤k := by omega
    by_cases hkd : k≤d
    · rw [evenCount_star hd hk le_rfl hkd]; simp
    have hdiv := Nat.div_mul_le_self k d
    have hd2 := Nat.mul_le_mul_left (k/d) hd
    have Hq : k/d+1<k := by omega
    have lo := ih (k/d) (by omega)
    have hi := ih (k/d+1) (by omega)
    rw [evenCount_rec d hd hk le_rfl (by omega)]
    unfold balancedStep
    exact Nat.add_pos_right _ (marks_chosen_positive _ _ lo hi)

theorem evenCount_positive_iff {d : ℕ} (hd : 2≤d) (k n : ℕ) :
    0<evenCount d hd k n ↔ k≤n := by
  constructor
  · intro h
    by_contra hh
    rw [evenCount_past d hd (by omega : n<k)] at h
    omega
  · intro h
    exact lt_of_lt_of_le (diagonal_positive hd k) (evenCount_mono hd k h)

end Dary.Carry
