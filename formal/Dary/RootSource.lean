import Dary.LeafRestriction
import Dary.RootBoxes

/-! The source recurrence on distinguished leaf-subsets. Shape-valued root
assignments are functions, so equal sibling shapes never contribute extra
permutations. A zero entry requests the one empty selection in that host slot. -/
namespace Dary.Root
noncomputable section
open Classical

def shapeSetoid : Setoid Tree where
  r := SameShape
  iseqv := ⟨SameShape.refl, SameShape.symm, SameShape.trans⟩

abbrev Shape := Quotient shapeSetoid

def shape (t : Tree) : Shape := Quotient.mk shapeSetoid t

@[simp] theorem shape_eq_shape {t u : Tree} : shape t = shape u ↔ SameShape t u :=
  Quotient.eq

@[simp] theorem shape_out (q : Shape) : shape q.out = q := Quotient.out_eq q

def optShape (r : Option Tree) : Option Shape := r.map shape

@[simp] theorem matching {p : Tree} {r : Option Tree} :
    Matches p r ↔ optShape r = some (shape p) := by
  cases r with
  | none => simp [Matches, optShape]
  | some t =>
    change (∃ u, some t = some u ∧ SameShape p u) ↔ some (shape t) = some (shape p)
    simp only [Option.some.injEq, exists_eq_left', shape_eq_shape]
    exact ⟨SameShape.symm, SameShape.symm⟩

@[simp] theorem isSome_optShape (r : Option Tree) : (optShape r).isSome = r.isSome := by
  cases r <;> rfl

/-- The joint leaf-subset is obtained by prefixing each selected position by its child index. -/
def reassemble {m : Nat} {ch : Fin m → Tree} (s : (i : Fin m) → Selection (ch i)) :
    Selection (.node m ch) := by
  classical exact (positions (.node m ch)).filter fun p => p.2 ∈ s p.1

@[simp] theorem mem_reassemble {m : Nat} {ch : Fin m → Tree} {s : (i : Fin m) → Selection (ch i)}
    {i : Fin m} {x : LeafPos (ch i)} :
    Sigma.mk i x ∈ reassemble s ↔ x ∈ s i := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨mem_positions _ _, h⟩⟩

/-- Actual subset choices in different child positions are independent,
including positions of isomorphic siblings. -/
def sectionEquiv {m : Nat} (ch : Fin m → Tree) :
    Selection (.node m ch) ≃ ((i : Fin m) → Selection (ch i)) where
  toFun := sectionAt
  invFun := reassemble
  left_inv s := by
    apply Finset.ext
    rintro ⟨i,x⟩
    exact mem_reassemble.trans mem_sectionAt
  right_inv s := by
    funext i
    ext x
    simp only [mem_reassemble, mem_sectionAt]

theorem getD_congr {r u : Option Tree} (h : optShape r = optShape u) :
    SameShape (r.getD .leaf) (u.getD .leaf) := by
  cases r with
  | none =>
    cases u with
    | none => exact .leaf
    | some v => contradiction
  | some t =>
    cases u with
    | none => contradiction
    | some v => exact shape_eq_shape.mp (Option.some.inj h)

theorem optShape_root_congr {m : Nat} {r u : Fin m → Option Tree}
    (h : ∀ i, optShape (r i) = optShape (u i)) :
    optShape (restrictRoot r) = optShape (restrictRoot u) := by
  have ho : occupiedSlots r = occupiedSlots u := by
    apply List.filter_congr
    intro i _
    simpa only [isSome_optShape] using congrArg Option.isSome (h i)
  unfold restrictRoot
  rw [← ho]
  cases he : occupiedSlots r with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => exact h a
    | cons b l =>
      apply congrArg some
      apply shape_eq_shape.mpr
      apply SameShape.node (Equiv.refl _)
      intro j
      exact getD_congr (h ((a :: b :: l).get j))

/-- Evaluate a root assignment independently of the chosen representatives of its shapes. -/
def rootShape {m : Nat} (a : Fin m → Option Shape) : Option Shape :=
  optShape (restrictRoot (fun i => (a i).map Quotient.out))

theorem rootShape_of_restrictions {m : Nat} (r : Fin m → Option Tree) :
    rootShape (fun i => optShape (r i)) = optShape (restrictRoot r) := by
  apply optShape_root_congr
  intro i
  change optShape ((optShape (r i)).map Quotient.out) = optShape (r i)
  cases r i with
  | none => rfl
  | some t => exact congrArg some (shape_out (shape t))

/-- Only the whole target or one of its immediate branches can occur in a
successful root assignment. -/
def ingredients (p : Tree) : Finset (Option Shape) := by
  classical
  exact match p with
  | .leaf => {none, some (shape .leaf)}
  | .node n f => insert none (insert (some (shape (.node n f)))
      (List.ofFn (fun j => some (shape (f j)))).toFinset)

@[simp] theorem none_mem_ingredients (p : Tree) : none ∈ ingredients p := by
  classical cases p <;> simp [ingredients]

@[simp] theorem self_mem_ingredients (p : Tree) : some (shape p) ∈ ingredients p := by
  classical cases p <;> simp [ingredients]

theorem child_mem_ingredients {n : Nat} (f : Fin n → Tree) (j : Fin n) :
    some (shape (f j)) ∈ ingredients (.node n f) := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)))

theorem ingredients_of_matching {m : Nat} {p : Tree} {r : Fin m → Option Tree}
    (h : Matches p (restrictRoot r)) (i : Fin m) : optShape (r i) ∈ ingredients p := by
  cases hr : r i with
  | none => exact none_mem_ingredients p
  | some u =>
    have hi : i ∈ occupiedSlots r := mem_occupiedSlots.mpr (by simp [hr])
    unfold restrictRoot at h
    cases ho : occupiedSlots r with
    | nil => simp [ho] at hi
    | cons a l =>
      cases l with
      | nil =>
        have hai : i = a := by simpa [ho] using hi
        subst a
        rw [ho] at h
        change Matches p (r i) at h
        rw [hr] at h
        have hh := matching.mp h
        change some (shape u) = some (shape p) at hh
        change some (shape u) ∈ _
        rw [hh]
        exact self_mem_ingredients p
      | cons b l =>
        rw [ho] at h
        obtain ⟨v, hv, hp⟩ := h
        cases hv
        cases hp with
        | node e hc =>
          have hi' : i ∈ a :: b :: l := ho ▸ hi
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi'
          have hs := hc (e.symm j)
          simp only [Equiv.apply_symm_apply, hj, hr, Option.getD_some] at hs
          change some (shape u) ∈ ingredients (.node _ _)
          rw [← shape_eq_shape.mpr hs]
          apply child_mem_ingredients

/-- Distinct admissible rows of the root. The membership proof is a proposition
and contributes no multiplicity, even when several child bijections witness it. -/
def rootKeys (p : Tree) (m : Nat) : Finset (Fin m → Option Shape) := by
  classical exact (box m (fun _ => ingredients p)).filter (fun a => rootShape a = some (shape p))

@[simp] theorem mem_rootKeys {m : Nat} {p : Tree} {a : Fin m → Option Shape} :
    a ∈ rootKeys p m ↔ (∀ i, a i ∈ ingredients p) ∧ rootShape a = some (shape p) := by
  classical simp [rootKeys]

theorem covered {m : Nat} {p : Tree} (r : Fin m → Option Tree) :
    (fun i => optShape (r i)) ∈ rootKeys p m ↔ Matches p (restrictRoot r) := by
  rw [mem_rootKeys, rootShape_of_restrictions, ← matching]
  exact ⟨And.right, fun h => ⟨ingredients_of_matching h, h⟩⟩

/-- Allowed subsets for one prescribed child shape or empty slot. -/
def slotSelections (q : Option Shape) (t : Tree) : Finset (Selection t) := by
  classical exact (selectionSets t).filter fun s => optShape (restrict t s) = q

@[simp] theorem mem_slotSelections {q : Option Shape} {t : Tree} {s : Selection t} :
    s ∈ slotSelections q t ↔ optShape (restrict t s) = q := by
  classical simp [slotSelections]

def slotCount (q : Option Shape) (t : Tree) : Nat := (slotSelections q t).card

@[simp] theorem slotCount_some (p t : Tree) : slotCount (some (shape p)) t = copies p t := by
  classical simp only [slotCount, slotSelections, copies, matching]

@[simp] theorem slotCount_none (t : Tree) : slotCount none t = 1 := by
  classical
  have he : slotSelections none t = {∅} := by
    ext s
    rw [mem_slotSelections, Finset.mem_singleton]
    change Option.map shape (restrict t s) = none ↔ s = ∅
    rw [Option.map_eq_none_iff, restrict_none_iff_empty]
  simp [slotCount, he]

/-- Cardinality of the source-level root decomposition, valid for every
ordered presentation of every unordered target and host. -/
theorem copies_node {m : Nat} (p : Tree) (ch : Fin m → Tree) :
    copies p (.node m ch) = score (rootKeys p m) (fun a i => slotCount (a i) (ch i)) := by
  classical
  let F := fun (a : Fin m → Option Shape) i => slotSelections (a i) (ch i)
  let keys := rootKeys p m
  calc
    copies p (.node m ch) =
      (unionOver keys.toList (fun a => box m (F a))).card := by
      apply Finset.card_equiv (sectionEquiv ch)
      intro s
      simp only [Finset.mem_filter, mem_selectionSets, true_and, mem_unionOver,
        Finset.mem_toList, mem_box, F, mem_slotSelections]
      change Matches p (restrictRoot (fun i => restrict (ch i) (sectionAt s i))) ↔
        ∃ a ∈ keys, ∀ i, optShape (restrict (ch i) (sectionAt s i)) = a i
      constructor
      · intro h
        exact ⟨_, (covered _).mpr h, fun _ => rfl⟩
      · rintro ⟨a, ha, h⟩
        exact (covered _).mp (funext h ▸ ha)
    _ = _ := by
      apply card_boxes
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro x xa xb
      apply hab
      funext i
      exact (mem_slotSelections.mp (mem_box.mp xa i)).symm.trans
        (mem_slotSelections.mp (mem_box.mp xb i))

end
end Dary.Root
