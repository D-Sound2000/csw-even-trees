import Dary.RootNumeric
import Dary.ProfileMultiplicity
import Mathlib.Tactic.Ring.Basic

/-! Elementary-symmetric identities for the transfer proof of arbitrary stars. -/
namespace Dary.Root.Star
noncomputable section

/-- The elementary symmetric function on the listed positions. -/
def elem (k : Nat) (xs : List Nat) : Nat :=
  Profile.marks (xs.map (fun x => (1,x))) k

@[simp] theorem elem_zero (xs : List Nat) : elem 0 xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [elem] using ih

@[simp] theorem elem_nil_succ (k : Nat) : elem (k+1) [] = 0 := rfl

@[simp] theorem elem_cons (k x : Nat) (xs : List Nat) :
    elem (k+1) (x :: xs) = elem (k+1) xs + x * elem k xs := by simp [elem]

theorem elem_perm (k : Nat) {xs ys : List Nat} (h : xs.Perm ys) : elem k xs = elem k ys :=
  Profile.marks_perm (h.map _) _

theorem elem_front_mono {x y : Nat} (h : x ≤ y) (k : Nat) (xs : List Nat) :
    elem k (x :: xs) ≤ elem k (y :: xs) := by
  cases k with
  | zero => simp
  | succ j => simp only [elem_cons]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Replacing extremes (s,x+1) by (s+1,x) has an exact crossing gain. -/
theorem transfer_identity (s x k : Nat) (mid : List Nat) (h : s ≤ x) :
    elem (k+2) ((s+1) :: x :: mid) =
      elem (k+2) (s :: (x+1) :: mid) + (x-s)*elem k mid := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [elem_cons, Nat.add_sub_cancel_left]
  ring1

/-- Every list entry, paired with the list left after deleting that particular
position. Repetitions remain separate positions, as required by double counting. -/
def deletions : List Nat → List (Nat × List Nat)
  | [] => []
  | x :: xs => (x,xs) :: ((deletions xs).map (fun p => (p.1,x :: p.2)))

theorem reinsert_perm {xs : List Nat} {p : Nat × List Nat} (h : p ∈ deletions xs) :
    xs.Perm (p.1 :: p.2) := by
  induction xs generalizing p with
  | nil => simp [deletions] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hp | hp
    · subst p; rfl
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ((ih hq).cons x).trans (List.Perm.swap _ _ _)

theorem firsts_deletions (xs : List Nat) : (deletions xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [deletions, List.map_map, Function.comp_def, ih]

theorem weighted_split {α : Type} (xs : List α) (x : Nat) (f g : α → Nat) :
    (xs.map (fun i => f i + x*g i)).sum =
      (xs.map f).sum + x * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, Nat.mul_add]; omega

theorem weighted_constant {α : Type} (xs : List α) (w : Nat) (f : α → Nat) :
    (xs.map (fun i => f i * w)).sum = (xs.map f).sum * w := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, Nat.add_mul]

/-- Euler's elementary-symmetric identity, counted by the distinguished chosen position. -/
theorem euler (k : Nat) (xs : List Nat) :
    ((deletions xs).map (fun p => p.1*elem k p.2)).sum = (k+1)*elem (k+1) xs := by
  induction xs generalizing k with
  | nil => simp [deletions]
  | cons x xs ih =>
    cases k with
    | zero =>
      have he := ih 0
      simp [firsts_deletions] at he
      simp [deletions, List.map_map, Function.comp_def, firsts_deletions, ← he, Nat.add_comm]
    | succ k =>
      simp only [deletions, List.map_cons, List.map_map, List.sum_cons, Function.comp_def, elem_cons]
      have hp : (fun p : Nat × List Nat => p.1 * (elem (k+1) p.2 + x * elem k p.2)) =
          (fun p : Nat × List Nat => p.1 * elem (k+1) p.2 + x*(p.1*elem k p.2)) := by
        funext p; ring1
      rw [hp, weighted_split, ih (k+1), ih k]
      ring1

theorem omit_min_bound (s k : Nat) (mid : List Nat) (hs : ∀ x ∈ mid, s ≤ x) :
    (k+1)*elem (k+1) (s :: mid) ≤ (s :: mid).sum * elem k mid := by
  rw [← euler]
  calc
    _ ≤ ((deletions (s :: mid)).map (fun p => p.1 * elem k mid)).sum := by
      apply sum_map_mono
      intro p hp
      apply Nat.mul_le_mul_left
      rcases List.mem_cons.mp hp with he | ht
      · subst p; rfl
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
        have hh := reinsert_perm hq
        have hy := hs q.1 (hh.mem_iff.mpr (by simp))
        exact (elem_front_mono hy k q.2).trans_eq (elem_perm k hh).symm
    _ = _ := by rw [weighted_constant, firsts_deletions]

/-- Multiplying the deletion identity gives the exact payment bound used when
the largest branch is joined to the remaining host. -/
theorem max_payment {s x k U : Nat} {mid : List Nat} (hs : ∀ a ∈ mid, s ≤ a)
    (hpaid : x*elem k mid ≤ (k+1)*U) :
    x*elem (k+1) (s :: mid) ≤ (s :: mid).sum * U := by
  have h1 := Nat.mul_le_mul_left x (omit_min_bound s k mid hs)
  have h2 := Nat.mul_le_mul_left (s :: mid).sum hpaid
  have h : (k+1)*(x*elem (k+1) (s :: mid)) ≤ (k+1)*((s :: mid).sum*U) := by
    calc
      _ = x*((k+1)*elem (k+1) (s :: mid)) := by ring1
      _ ≤ x*((s :: mid).sum*elem k mid) := h1
      _ = (s :: mid).sum*(x*elem k mid) := by ring1
      _ ≤ (s :: mid).sum*((k+1)*U) := h2
      _ = _ := by ring1
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- Uniform row bounds by the product expansion; all multiplicities are exact. -/
theorem elem_lower (k s : Nat) (xs : List Nat) (hs : ∀ x ∈ xs, s ≤ x) :
    xs.length.choose k * s^k ≤ elem k xs := by
  have h : (List.replicate xs.length (1,s)).Forall₂
      (fun x y : Nat × Nat => x.1 ≤ y.1 ∧ x.2 ≤ y.2) (xs.map (fun x => (1,x))) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.length_cons, List.replicate_succ, List.map_cons]
      exact .cons ⟨le_rfl, hs x (by simp)⟩ (ih (fun a ha => hs a (by simp [ha])))
  simpa [elem, Profile.marks_replicate] using Profile.marks_monotone h k

theorem elem_upper (k s : Nat) (xs : List Nat) (hs : ∀ x ∈ xs, x ≤ s) :
    elem k xs ≤ xs.length.choose k * s^k := by
  have h : (xs.map (fun x => (1,x))).Forall₂
      (fun x y : Nat × Nat => x.1 ≤ y.1 ∧ x.2 ≤ y.2) (List.replicate xs.length (1,s)) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.length_cons, List.replicate_succ, List.map_cons]
      exact .cons ⟨le_rfl, hs x (by simp)⟩ (ih (fun a ha => hs a (by simp [ha])))
  simpa [elem, Profile.marks_replicate] using Profile.marks_monotone h k

end
end Dary.Root.Star
