import Dary.TreeEven
import Dary.LeafSize
import Mathlib.Data.Nat.Choose.Basic

namespace Dary
noncomputable section
open Classical

/-- The k-element subsets of an explicit finite list of positions. -/
def sizeFamily {α : Type} (l : List α) (k : Nat) : Finset (Finset α) :=
  (subsetFamily l).filter fun s => s.card = k

theorem mem_sizeFamily {α : Type} (l : List α) (k : Nat) (s : Finset α) :
    s ∈ sizeFamily l k ↔ (∀ x ∈ s, x ∈ l) ∧ s.card = k := by
  simp [sizeFamily, mem_subsetFamily]

theorem sizeFamily_zero {α : Type} (l : List α) : sizeFamily l 0 = {∅} := by
  ext s
  rw [mem_sizeFamily]
  simp only [Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · exact And.right
  · rintro rfl; simp

theorem sizeFamily_cons {α : Type} (a : α) (l : List α) (ha : a ∉ l) (k : Nat) :
    sizeFamily (a::l) (k+1) =
      sizeFamily l (k+1) ∪ (sizeFamily l k).image (insert a) := by
  ext s
  simp only [mem_sizeFamily, Finset.mem_union, Finset.mem_image, List.mem_cons]
  constructor
  · rintro ⟨h, c⟩
    by_cases inS : a ∈ s
    · right
      refine ⟨s.erase a, ⟨?_, ?_⟩, Finset.insert_erase inS⟩
      · intro x hx
        exact (h x (Finset.mem_of_mem_erase hx)).resolve_left (Finset.ne_of_mem_erase hx)
      · rw [Finset.card_erase_of_mem inS, c]; omega
    · exact Or.inl ⟨fun x hx => (h x hx).resolve_left (fun e => inS (e ▸ hx)), c⟩
  · rintro (⟨h,c⟩ | ⟨u,⟨h,c⟩,rfl⟩)
    · exact ⟨fun x hx => Or.inr (h x hx), c⟩
    · have hu : a ∉ u := fun hmem => ha (h _ hmem)
      exact ⟨fun x hx => (Finset.mem_insert.mp hx).imp_right (h x),
        by rw [Finset.card_insert_of_not_mem hu, c]⟩

theorem sizeFamily_card {α : Type} (l : List α) (hn : l.Nodup) (k : Nat) :
    (sizeFamily l k).card = l.length.choose k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [sizeFamily_zero]
    | succ k =>
      have empty : sizeFamily ([] : List α) (k+1) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro s hs
        obtain ⟨h, c⟩ := (mem_sizeFamily _ _ _).mp hs
        have he : s = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun x hx => by simpa using h x hx)
        simp [he] at c
      simp [empty]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    cases k with
    | zero => simp [sizeFamily_zero]
    | succ k =>
      have absent : ∀ j s, s ∈ sizeFamily l j → a ∉ s :=
        fun j s hs hm => ha (((mem_sizeFamily l j s).mp hs).1 a hm)
      have disj : Disjoint (sizeFamily l (k+1)) ((sizeFamily l k).image (insert a)) := by
        apply Finset.disjoint_left.mpr
        intro s hs hm
        obtain ⟨v,_, rfl⟩ := Finset.mem_image.mp hm
        exact absent _ _ hs (Finset.mem_insert_self _ _)
      have inj : Set.InjOn (insert a) (↑(sizeFamily l k) : Set (Finset α)) := by
        intro s hs t ht eq
        have nice := congrArg (fun u : Finset α => u.erase a) eq
        simpa [absent _ _ hs, absent _ _ ht] using nice
      rw [sizeFamily_cons a l ha k, Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn inj,
        ih hl (k+1), ih hl k, List.length_cons, Nat.choose_succ_succ, Nat.add_comm]

theorem selectionSize_card (t : Tree) (k : Nat) :
    ((selectionSets t).filter fun S => S.card = k).card = (leaves t).choose k := by
  simpa only [selectionSets, sizeFamily, leafList_length] using
    sizeFamily_card (leafList t) (leafList_nodup t) k

/-- In a star, any selection of at least two leaves induces that cardinality's
star. The statement is equality of the restricted positioned trees. -/
theorem restrict_star {n : Nat} (s : Selection (star n)) (hs : 2 ≤ s.card) :
    restrict (star n) s = some (star s.card) := by
  let R : Fin n → Option Tree := fun i => restrict .leaf (sectionAt s i)
  have hr : restrict (star n) s = restrictRoot R := rfl
  have card : optionLeaves (restrictRoot R) = s.card := hr ▸ optionLeaves_restrict _ _
  have simple : ∀ i, (R i).getD .leaf = .leaf := by
    intro i; dsimp only [R]; rw [restrict_leaf]; split <;> rfl
  have small : ∀ i, optionLeaves (R i) ≤ 1 := by
    intro i; dsimp only [R]; rw [restrict_leaf]; split <;> decide
  rw [hr]
  cases ho : occupiedSlots R with
  | nil =>
    simp [restrictRoot, ho, optionLeaves] at card
    omega
  | cons i rest =>
    cases rest with
    | nil =>
      have h := small i
      simp [restrictRoot, ho] at card
      omega
    | cons j u =>
      have cen : restrictRoot R = some (star (u.length+2)) := by
        simp [restrictRoot, ho, simple, star]
      rw [cen] at card ⊢
      simp only [optionLeaves, leaves_star] at card
      rw [card]

theorem copies_star_star {k n : Nat} (hk : 2 ≤ k) :
    copies (star k) (star n) = n.choose k := by
  have sets : ((selectionSets (star n)).filter fun S => Matches (star k) (restrict (star n) S)) =
      ((selectionSets (star n)).filter fun S => S.card = k) := by
    ext S
    simp only [Finset.mem_filter, mem_selectionSets, true_and]
    constructor
    · intro h; simpa using matches_card h
    · intro h
      refine ⟨star k, ?_, SameShape.refl _⟩
      rw [restrict_star _ (by omega), h]
  rw [copies, sets, selectionSize_card, leaves_star]

end
end Dary
