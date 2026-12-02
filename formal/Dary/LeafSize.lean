import Dary.LeafRestriction
import Mathlib.Data.List.Nodup

namespace Dary

theorem map_ofFn_eq {α β : Type*} {m : Nat} (f : Fin m → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  apply List.ext_getElem <;> simp

theorem ofFn_get_map {α β : Type*} (xs : List α) (f : α → β) :
    (List.ofFn fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
  apply List.ext_getElem <;> simp [List.get_eq_getElem]

theorem nodup_finIndices (m : Nat) : (List.ofFn (id : Fin m → Fin m)).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j h
  simpa [Fin.ext_iff] using h

theorem nodup_occupiedSlots {m : Nat} (r : Fin m → Option Tree) :
    (occupiedSlots r).Nodup := (nodup_finIndices m).filter _

@[simp] theorem leafList_length (t : Tree) : (leafList t).length = leaves t := by
  induction t with
  | leaf => rfl
  | node m ch ih => simp [leafList, leaves, map_ofFn_eq, ih]

theorem leafList_nodup (t : Tree) : (leafList t).Nodup := by
  induction t with
  | leaf => simp [leafList]
  | node m ch ih =>
    apply List.nodup_flatten.mpr
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact List.Nodup.map (by intro x y h; cases h; rfl) (ih i)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      apply List.disjoint_left.mpr
      intro x hx h'x
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp h'x
      have he := congrArg (fun p => (Sigma.fst p).val) (ha.trans hb.symm)
      exact (Nat.ne_of_lt hij) he

@[simp] theorem positions_card (t : Tree) : (positions t).card = leaves t := by
  classical
  rw [positions, List.toFinset_card_of_nodup (leafList_nodup t), leafList_length]

theorem SameShape.leafEquiv {s t : Tree} (h : SameShape s t) : Nonempty (LeafPos s ≃ LeafPos t) := by
  induction h with
  | leaf => exact ⟨Equiv.refl _⟩
  | node e _ ih => exact ⟨Equiv.sigmaCongr e (fun i => Classical.choice (ih i))⟩

theorem leaves_eq_of_sameShape {s t : Tree} (h : SameShape s t) : leaves s = leaves t := by
  classical
  obtain ⟨e⟩ := h.leafEquiv
  have hh : (positions s).image e = positions t := by
    ext x
    simp [e.surjective x]
  rw [← positions_card, ← positions_card, ← hh, Finset.card_image_of_injective _ e.injective]

noncomputable def selectedList (t : Tree) (s : Selection t) : List (LeafPos t) := by
  classical exact (leafList t).filter fun x => x ∈ s

theorem selectedList_length (t : Tree) (s : Selection t) : (selectedList t s).length = s.card := by
  classical
  have hh : (selectedList t s).toFinset = s := by ext x; simp [selectedList]
  have hn : (selectedList t s).Nodup := (leafList_nodup t).filter _
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card hh)

theorem section_card_sum {m : Nat} {ch : Fin m → Tree} (s : Selection (.node m ch)) :
    (List.ofFn fun i => (sectionAt s i).card).sum = s.card := by
  classical
  rw [← selectedList_length]
  unfold selectedList leafList
  simp only [List.filter_flatten, List.length_flatten, map_ofFn_eq, List.filter_map, List.length_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [← selectedList_length]
  unfold selectedList
  congr 2
  funext x
  simp [Function.comp_def]

def optionLeaves : Option Tree → Nat
  | none => 0
  | some t => leaves t

theorem sum_filter_zeros {α : Type*} (xs : List α) (p : α → Bool) (f : α → Nat)
    (h : ∀ x ∈ xs, p x = false → f x = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := ih (fun x hx => h x (by simp [hx]))
    cases hh : p a <;> simp [hh, ht, h a (by simp)]

/-- Suppression preserves the total number of leaves in surviving children. -/
theorem optionLeaves_restrictRoot {m : Nat} (r : Fin m → Option Tree) :
    optionLeaves (restrictRoot r) = (List.ofFn fun i => optionLeaves (r i)).sum := by
  have hs : ((occupiedSlots r).map fun i => optionLeaves (r i)).sum =
      (List.ofFn fun i => optionLeaves (r i)).sum := by
    unfold occupiedSlots
    rw [sum_filter_zeros, map_ofFn_eq]
    · rfl
    · intro i _ hh
      cases h : r i <;> simp_all [optionLeaves]
  rw [← hs]
  cases hh : occupiedSlots r with
  | nil => simp [restrictRoot, hh, optionLeaves]
  | cons i rest =>
    cases rest with
    | nil => simp [restrictRoot, hh]
    | cons j xs =>
      simp only [restrictRoot, hh, optionLeaves, leaves]
      change (List.ofFn fun k : Fin (i :: j :: xs).length =>
        leaves ((r ((i :: j :: xs).get k)).getD .leaf)).sum = _
      rw [ofFn_get_map (i :: j :: xs) (fun v => leaves ((r v).getD .leaf))]
      congr 1
      apply List.map_congr_left
      intro v hv
      have hm := mem_occupiedSlots.mp (hh ▸ hv : v ∈ occupiedSlots r)
      cases he : r v <;> simp_all [optionLeaves]

/-- The induced tree has exactly one leaf per selected position. -/
theorem optionLeaves_restrict (t : Tree) (s : Selection t) :
    optionLeaves (restrict t s) = s.card := by
  classical
  induction t with
  | leaf =>
    rw [restrict_leaf]
    split
    · rename_i h
      have he : s = {PUnit.unit} := by ext x; cases x; simp [h]
      rw [he]; simp [optionLeaves, leaves]
    · rename_i h
      have he : s = ∅ := by ext x; cases x; simp [h]
      rw [he]; rfl
  | node m ch ih =>
    rw [restrict_node, optionLeaves_restrictRoot]
    simpa only [ih] using section_card_sum s

theorem leaves_restrict {t u : Tree} {s : Selection t} (h : restrict t s = some u) :
    leaves u = s.card := by simpa [h, optionLeaves] using optionLeaves_restrict t s

theorem matches_card {p t : Tree} {s : Selection t} (h : Matches p (restrict t s)) :
    s.card = leaves p := by
  obtain ⟨u,hu,hp⟩ := h
  exact (leaves_restrict hu).symm.trans (leaves_eq_of_sameShape hp).symm

theorem copies_eq_zero_of_lt {p t : Tree} (h : leaves t < leaves p) :
    copies p t = 0 := by
  classical
  unfold copies
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro s hs
  have hc := matches_card (Finset.mem_filter.mp hs).2
  have hle := Finset.card_le_card (show s ⊆ positions t from fun x _ => mem_positions t x)
  rw [positions_card] at hle
  omega

end Dary
