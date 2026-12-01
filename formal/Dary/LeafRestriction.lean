import Dary.TreeCore

namespace Dary

theorem occupiedSlots_eq_nil_iff {m : Nat} (r : Fin m → Option Tree) :
    occupiedSlots r = [] ↔ ∀ i, r i = none := by
  constructor
  · intro h i
    have hm : i ∉ occupiedSlots r := by simp [h]
    simpa using hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp [h]

theorem restrictRoot_none_iff {m : Nat} (r : Fin m → Option Tree) :
    restrictRoot r = none ↔ ∀ i, r i = none := by
  rw [← occupiedSlots_eq_nil_iff]
  cases h : occupiedSlots r with
  | nil => simp [restrictRoot, h]
  | cons i rest =>
    cases rest with
    | nil =>
      have hi : i ∈ occupiedSlots r := by simp [h]
      have hp := mem_occupiedSlots.mp hi
      simp only [restrictRoot, h, reduceCtorEq, iff_false]
      intro hn
      simp [hn] at hp
    | cons j js => simp [restrictRoot, h]

theorem sections_empty_iff {m : Nat} {ch : Fin m → Tree} (s : Selection (.node m ch)) :
    (∀ i, sectionAt s i = ∅) ↔ s = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    rintro ⟨i,x⟩ hx
    have hm : x ∈ sectionAt s i := mem_sectionAt.mpr hx
    simp [h i] at hm
  · rintro rfl i
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    simp

@[simp] theorem restrict_none_iff_empty (t : Tree) (s : Selection t) :
    restrict t s = none ↔ s = ∅ := by
  induction t with
  | leaf =>
    rw [restrict_leaf]
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      intro he
      simp [he] at h
    · rename_i h
      simp only [true_iff]
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro x
      cases x
      exact h
  | node m ch ih =>
    rw [restrict_node, restrictRoot_none_iff]
    simp only [ih]
    exact sections_empty_iff s

@[simp] theorem restrict_empty (t : Tree) : restrict t ∅ = none :=
  (restrict_none_iff_empty t ∅).mpr rfl

end Dary
