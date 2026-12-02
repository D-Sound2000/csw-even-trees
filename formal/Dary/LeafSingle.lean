import Dary.LeafSize
import Dary.TreeEven

namespace Dary

theorem restrictRoot_one_slot {m : Nat} {r : Fin m → Option Tree} (i : Fin m)
    (h : ∀ j, j ≠ i → r j = none) : restrictRoot r = r i := by
  cases hi : r i with
  | none =>
    exact (restrictRoot_none_iff r).mpr fun j => by by_cases he : j = i <;> simp_all
  | some u =>
    have hm : ∀ j, j ∈ occupiedSlots r ↔ j = i := by
      intro j
      by_cases he : j = i <;> simp_all
    have hd := nodup_occupiedSlots r
    cases ho : occupiedSlots r with
    | nil => have := (hm i).mpr rfl; simp [ho] at this
    | cons a xs =>
      have ha := (hm a).mp (by simp [ho])
      subst a
      cases xs with
      | nil => simp [restrictRoot, ho, hi]
      | cons b xs =>
        have hb := (hm b).mp (by simp [ho])
        subst b
        simp [ho] at hd

theorem sectionAt_singleton_eq {m : Nat} {ch : Fin m → Tree} (i : Fin m) (x : LeafPos (ch i)) :
    sectionAt ({Sigma.mk i x} : Selection (.node m ch)) i = {x} := by
  classical
  ext y
  rw [mem_sectionAt]
  simp only [Finset.mem_singleton]
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

theorem sectionAt_singleton_ne {m : Nat} {ch : Fin m → Tree} (i : Fin m) (x : LeafPos (ch i))
    {j : Fin m} (h : j ≠ i) :
    sectionAt ({Sigma.mk i x} : Selection (.node m ch)) j = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro y hy
  exact h (congrArg Sigma.fst (Finset.mem_singleton.mp (mem_sectionAt.mp hy)))

@[simp] theorem restrict_singleton (t : Tree) (x : LeafPos t) :
    restrict t {x} = some .leaf := by
  classical
  induction t with
  | leaf => cases x; simp [restrict_leaf]
  | node m ch ih =>
    rcases x with ⟨i,x⟩
    rw [restrict_node, restrictRoot_one_slot i, sectionAt_singleton_eq, ih]
    intro j h
    rw [sectionAt_singleton_ne i x h, restrict_empty]

theorem matches_leaf_iff (t : Tree) (s : Selection t) :
    Matches .leaf (restrict t s) ↔ s.card = 1 := by
  constructor
  · exact matches_card
  · intro h
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨_, restrict_singleton t x, .leaf⟩

@[simp] theorem copies_leaf (t : Tree) : copies .leaf t = leaves t := by
  classical
  have hh : ((selectionSets t).filter (fun s => Matches .leaf (restrict t s))) =
      (positions t).image (fun x => ({x} : Selection t)) := by
    ext s
    simp only [Finset.mem_filter, mem_selectionSets, true_and, matches_leaf_iff,
      Finset.card_eq_one, Finset.mem_image, mem_positions]
    exact ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩, fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩
  rw [copies, hh, Finset.card_image_of_injective _ (by intro x y h; simpa using h), positions_card]

/-- Every host ties the even host for a one-leaf pattern. -/
theorem extremality_one (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) (t : Tree) (h : leaves t = n) :
    copies (evenTree d 1 hd (by decide)) t =
      copies (evenTree d 1 hd (by decide)) (evenTree d n hd hn) := by simp [h]

end Dary
