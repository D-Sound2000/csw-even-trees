import Dary.LeafSize

namespace Dary
noncomputable section
open Classical

def copySets (p t : Tree) : Finset (Selection t) :=
  (selectionSets t).filter fun s => Matches p (restrict t s)

@[simp] theorem mem_copySets (p t : Tree) (s : Selection t) :
    s ∈ copySets p t ↔ Matches p (restrict t s) := by simp [copySets]

@[simp] theorem card_copySets (p t : Tree) : (copySets p t).card = copies p t := rfl

def hits (p t : Tree) (x : LeafPos t) : Finset (Selection t) :=
  (copySets p t).filter (fun s => x ∈ s)

def misses (p t : Tree) (x : LeafPos t) : Finset (Selection t) :=
  (copySets p t).filter (fun s => x ∉ s)

theorem mass_add_nat {α : Type*} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem mass_const_nat {α : Type*} (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem mass_le_nat {α : Type*} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem mass_decide_length {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter (fun x => decide (p x))).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- A finite incidence table is counted by columns or by rows. -/
theorem count_incidence {α β : Type*} (l : List α) (F : Finset β)
    (P : α → β → Prop) [∀ x s, Decidable (P x s)] (k : Nat)
    (h : ∀ s ∈ F, (l.filter (fun x => decide (P x s))).length = k) :
    (l.map (fun x => (F.filter (P x)).card)).sum = k * F.card := by
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert b F hb ih =>
    have hd : ∀ x, ((insert b F).filter (P x)).card =
        (if P x b then 1 else 0) + (F.filter (P x)).card := by
      intro x
      by_cases hx : P x b <;> simp [hx, hb, Finset.filter_insert, Nat.add_comm]
    simp only [hd, mass_add_nat, mass_decide_length, h b (by simp), Finset.card_insert_of_not_mem hb,
      ih (fun s hs => h s (Finset.mem_insert_of_mem hs)), Nat.mul_succ]
    omega

theorem total_hits (p t : Tree) :
    ((leafList t).map fun x => (hits p t x).card).sum = leaves p * copies p t := by
  unfold hits
  rw [← card_copySets]
  apply count_incidence (leafList t) (copySets p t) (fun x s => x ∈ s)
  intro s hs
  exact (selectedList_length t s).trans (matches_card ((mem_copySets _ _ _).mp hs))

theorem filter_complement_length {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (¬ P x))).length + (l.filter (fun x => decide (P x))).length =
      l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h] at ih ⊢ <;> omega

theorem total_misses (p t : Tree) :
    ((leafList t).map fun x => (misses p t x).card).sum = (leaves t - leaves p) * copies p t := by
  unfold misses
  rw [← card_copySets]
  apply count_incidence (leafList t) (copySets p t) (fun x s => x ∉ s)
  intro s hs
  have h := filter_complement_length (leafList t) (fun x => x ∈ s)
  have hc := (selectedList_length t s).trans (matches_card ((mem_copySets _ _ _).mp hs))
  unfold selectedList at hc
  simp only [leafList_length] at h
  omega

end
end Dary
