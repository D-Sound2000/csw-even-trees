import Dary.Profile
import Mathlib.Tactic.Ring.Basic

namespace Dary.Profile

/-- Reordering arbitrary children does not change the crossing count. -/
theorem marks_perm {xs ys : List (Nat × Nat)} (h : xs.Perm ys) (b : Nat) :
    marks xs b = marks ys b := by
  induction h generalizing b with
  | nil => rfl
  | cons a _ ih => cases b <;> simp [ih]
  | swap a c ts =>
    cases b with
    | zero => simp; ring1
    | succ b =>
      cases b with
      | zero => simp; ring1
      | succ b => simp; ring1
  | trans _ _ ih1 ih2 => exact (ih1 b).trans (ih2 b)

/-- Pointwise improvement in either target width improves every crossing
coefficient, even when one or both within-branch counts vanish. -/
theorem marks_monotone {xs ys : List (Nat × Nat)}
    (h : List.Forall₂ (fun x y : Nat × Nat => x.1 ≤ y.1 ∧ x.2 ≤ y.2) xs ys) (b : Nat) :
    marks xs b ≤ marks ys b := by
  induction h generalizing b with
  | nil => exact Nat.le_refl _
  | cons hx _ ih =>
    cases b with
    | zero => exact Nat.mul_le_mul hx.1 (ih 0)
    | succ j =>
      exact Nat.add_le_add (Nat.mul_le_mul hx.1 (ih (j+1))) (Nat.mul_le_mul hx.2 (ih j))

/-- A closed recurrence on all smaller hosts uniquely specifies the exact
even-on-even table, so the numerical evaluator may be used after proving
these equations for leaf sets. -/
structure ProfileEquations (d : Nat) (C : Nat → Nat → Nat) : Prop where
  emptyTarget : ∀ n, C 0 n = 1
  singleton : ∀ n, C 1 n = n
  unsupported : ∀ k n, n < k → C k n = 0
  star : ∀ k n, 2 ≤ k → k ≤ n → n ≤ d → C k n = n.choose k
  branch : ∀ k n, 2 ≤ k → k ≤ n → d < n →
    C k n = balancedStep d k n (fun i => C i (n/d)) (fun i => C i (n/d+1))

theorem evenCount_star {d : Nat} (hd : 2 ≤ d) {k n : Nat} (hk : 2 ≤ k)
    (hkn : k ≤ n) (hn : n ≤ d) : evenCount d hd k n = n.choose k := by
  rw [evenCount]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega,
    Nat.not_lt.mpr hkn, hn]

theorem evenCount_equations (d : Nat) (hd : 2 ≤ d) :
    ProfileEquations d (evenCount d hd) where
  emptyTarget := evenCount_empty d hd
  singleton := evenCount_one d hd
  unsupported := fun _ _ h => evenCount_past d hd h
  star := fun _ _ => evenCount_star hd
  branch := fun _ _ => evenCount_rec d hd

theorem profile_unique (d : Nat) (hd : 2 ≤ d) {C : Nat → Nat → Nat}
    (hC : ProfileEquations d C) (k n : Nat) : C k n = evenCount d hd k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : k = 0
    · subst k; exact (hC.emptyTarget _).trans (evenCount_empty d hd _).symm
    by_cases h1 : k = 1
    · subst k; exact (hC.singleton _).trans (evenCount_one d hd _).symm
    by_cases small : n < k
    · exact (hC.unsupported _ _ small).trans (evenCount_past d hd small).symm
    have hk : 2 ≤ k := by omega
    have hkn : k ≤ n := by omega
    by_cases hn : n ≤ d
    · exact (hC.star _ _ hk hkn hn).trans (evenCount_star hd hk hkn hn).symm
    have hnd : d < n := by omega
    have hq := Nat.div_mul_le_self n d
    have h2 := Nat.mul_le_mul_left (n/d) hd
    have lo : n/d < n := by omega
    have hi : n/d+1 < n := by omega
    rw [hC.branch _ _ hk hkn hnd, evenCount_rec d hd hk hkn hnd]
    have clo : (fun i => C i (n/d)) = (fun i => evenCount d hd i (n/d)) :=
      funext fun i => ih (n/d) lo i
    have chi : (fun i => C i (n/d+1)) = (fun i => evenCount d hd i (n/d+1)) :=
      funext fun i => ih (n/d+1) hi i
    rw [clo, chi]

end Dary.Profile
