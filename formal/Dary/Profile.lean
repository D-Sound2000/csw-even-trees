import Mathlib.Data.Nat.Choose.Basic

/-! Coefficients count choices of *positions* for the larger target branch. The
target's children are not labeled. For a host with balanced capacities, only
the numbers of large and small slots enter the coefficient. -/
namespace Dary.Profile

/-- The coefficient of degree b in the product over all ordered host slots of
(a + z b). Every occurrence of a slot is used exactly once. -/
def marks : List (Nat × Nat) → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | (f, _) :: xs, 0 => f * marks xs 0
  | (f, g) :: xs, j + 1 => f * marks xs (j + 1) + g * marks xs j

@[simp] theorem marks_nil_zero : marks [] 0 = 1 := rfl
@[simp] theorem marks_nil_succ (j : Nat) : marks [] (j+1) = 0 := rfl
@[simp] theorem marks_cons_zero (x : Nat × Nat) (xs) :
    marks (x :: xs) 0 = x.1 * marks xs 0 := rfl
@[simp] theorem marks_cons_succ (x : Nat × Nat) (xs) (j) :
    marks (x :: xs) (j+1) = x.1 * marks xs (j+1) + x.2 * marks xs j := rfl

theorem marks_zero (xs : List (Nat × Nat)) : marks xs 0 = (xs.map Prod.fst).foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem marks_past (xs : List (Nat × Nat)) (j : Nat) (h : xs.length < j) :
    marks xs j = 0 := by
  induction xs generalizing j with
  | nil =>
    cases j with
    | zero => simp at h
    | succ j => rfl
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons] at h
      simp [ih j (by omega), ih (j+1) (by omega)]

theorem marks_top (xs : List (Nat × Nat)) :
    marks xs xs.length = (xs.map Prod.snd).foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [marks_past xs (xs.length+1) (by omega), ih]

/-- Even-host capacities in order, with zeroes present if n < d. -/
def capacities (d n : Nat) : List Nat :=
  List.replicate (d - n%d) (n/d) ++ List.replicate (n%d) (n/d+1)

theorem capacities_length (d n : Nat) (hd : 0 < d) :
    (capacities d n).length = d := by
  have := Nat.mod_lt n hd
  simp [capacities]
  omega

theorem capacities_strict (d n : Nat) (hd : 2 ≤ d) (hn : d < n)
    {x : Nat} (hx : x ∈ capacities d n) : x < n := by
  have q := Nat.div_lt_self (by omega : 0 < n) (by omega : 1 < d)
  have hmul := Nat.div_mul_le_self n d
  have low : n/d+1 < n := by
    by_cases hq : n/d = 0
    · omega
    have h2 : (n/d)*2 ≤ (n/d)*d := Nat.mul_le_mul_left _ hd
    omega
  simp only [capacities, List.mem_append, List.mem_replicate] at hx
  rcases hx with h | h <;> omega

/-- Evaluate all terms of the balanced root formula using two host capacities.
The four arguments of the crossing products are values from adjacent target
columns. The first term counts subsets confined to a single host child. -/
def balancedStep (d k n : Nat) (lo hi : Nat → Nat) : Nat :=
  let p := k/d
  let b := k%d
  let r := n%d
  let light := (lo p, lo (p+1))
  let heavy := (hi p, hi (p+1))
  (d-r)*lo k + r*hi k +
    marks (List.replicate (d-r) light ++ List.replicate r heavy) b

/-- Total evaluator. For d≥2, k=0 is the empty-pattern convention. At
n≤d the host is a star (or a single leaf, or the empty padding object).
Each nontrivial recursive call has strictly fewer host leaves. -/
def evenCount (d : Nat) (hd : 2 ≤ d) (k n : Nat) : Nat :=
  if k = 0 then 1 else if k = 1 then n else if k > n then 0 else
  if hn : n ≤ d then n.choose k else
    balancedStep d k n (fun i => evenCount d hd i (n/d))
      (fun i => evenCount d hd i (n/d+1))
termination_by n
decreasing_by
  all_goals
    have hh := Nat.div_mul_le_self n d
    have h2 := Nat.mul_le_mul_left (n/d) hd
    omega

@[simp] theorem evenCount_empty (d) (hd : 2 ≤ d) (n) : evenCount d hd 0 n = 1 := by
  rw [evenCount]; simp
@[simp] theorem evenCount_one (d) (hd : 2 ≤ d) (n) : evenCount d hd 1 n = n := by
  rw [evenCount]; simp

theorem evenCount_past (d) (hd : 2 ≤ d) {k n} (hk : n < k) : evenCount d hd k n = 0 := by
  by_cases h : k = 1
  · subst k; simp; omega
  · rw [evenCount]; simp [h, hk, show k ≠ 0 by omega]

theorem evenCount_rec (d) (hd : 2 ≤ d) {k n} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnd : d < n) :
    evenCount d hd k n =
      balancedStep d k n (fun i => evenCount d hd i (n/d))
        (fun i => evenCount d hd i (n/d+1)) := by
  rw [evenCount]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega,
    Nat.not_lt.mpr hkn, Nat.not_le.mpr hnd]

end Dary.Profile
