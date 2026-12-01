import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Init.Data.List.OfFn

/-! Children of a rooted host have positions. A shape is compared up to an
independent permutation of the children at each internal vertex. -/

namespace Dary

inductive Tree where
  | leaf : Tree
  | node (m : Nat) (child : Fin m → Tree) : Tree

/-- Distinct leaves are named by their whole path of child positions. -/
def LeafPos : Tree → Type
  | .leaf => PUnit
  | .node _ ch => (i : _) × LeafPos (ch i)

def leaves : Tree → Nat
  | .leaf => 1
  | .node _ ch => (List.ofFn fun i => leaves (ch i)).sum

/-- An admissible host has between two and d children at every internal root. -/
def Arity (d : Nat) : Tree → Prop
  | .leaf => True
  | .node m ch => 2 ≤ m ∧ m ≤ d ∧ ∀ i, Arity d (ch i)

inductive SameShape : Tree → Tree → Prop
  | leaf : SameShape .leaf .leaf
  | node {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree}
      (e : Fin m ≃ Fin n) (children : ∀ i, SameShape (f i) (g (e i))) :
      SameShape (.node m f) (.node n g)

@[simp] theorem sameShape_node_iff {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree} :
    SameShape (.node m f) (.node n g) ↔ ∃ e : Fin m ≃ Fin n, ∀ i, SameShape (f i) (g (e i)) := by
  constructor
  · intro h
    cases h with
    | node e h => exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    exact .node e h

@[simp] theorem sameShape_leaf_iff {u : Tree} : SameShape .leaf u ↔ u = .leaf := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .leaf

@[refl] theorem SameShape.refl (t : Tree) : SameShape t t := by
  induction t with
  | leaf => exact .leaf
  | node _ ch ih => exact .node (Equiv.refl _) ih

@[symm] theorem SameShape.symm {t u : Tree} (h : SameShape t u) : SameShape u t := by
  induction h with
  | leaf => exact .leaf
  | node e _ ih => exact .node e.symm (fun j => by simpa using ih (e.symm j))

@[trans] theorem SameShape.trans {s t u : Tree} (h : SameShape s t) (g : SameShape t u) :
    SameShape s u := by
  induction h generalizing u with
  | leaf => exact g
  | node e _ ih =>
    cases g with
    | node e' h' => exact .node (e.trans e') (fun i => ih i (h' (e i)))

/-- Enumerate paths once in depth-first order. -/
def leafList : (t : Tree) → List (LeafPos t)
  | .leaf => [PUnit.unit]
  | .node _ ch => (List.ofFn fun i => (leafList (ch i)).map (Sigma.mk i)).flatten

@[simp] theorem mem_leafList (t : Tree) (p : LeafPos t) : p ∈ leafList t := by
  induction t with
  | leaf => cases p; simp [leafList]
  | node m ch ih =>
    rcases p with ⟨j,x⟩
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_map.mpr ⟨x, ih j x, rfl⟩⟩

/-- Explicit universal finite set of a host's leaf positions. -/
noncomputable def positions (t : Tree) : Finset (LeafPos t) := by
  classical exact (leafList t).toFinset

@[simp] theorem mem_positions (t : Tree) (p : LeafPos t) : p ∈ positions t := by
  classical simp [positions]

abbrev Selection (t : Tree) := Finset (LeafPos t)

/-- The projection of a subset into one child. Prefixing the path by i is
injective even when two children have identical rooted shapes. -/
noncomputable def sectionAt {m : Nat} {ch : Fin m → Tree}
    (S : Selection (.node m ch)) (i : Fin m) : Selection (ch i) := by
  classical exact (positions (ch i)).filter fun p => Sigma.mk i p ∈ S

@[simp] theorem mem_sectionAt {m : Nat} {ch : Fin m → Tree}
    {S : Selection (.node m ch)} {i : Fin m} {p : LeafPos (ch i)} :
    p ∈ sectionAt S i ↔ Sigma.mk i p ∈ S := by
  classical simp [sectionAt]

/-- Enumerate all subsets of the elements of a finite list. The use of a
finset ensures each subset occurs exactly once. -/
noncomputable def subsetFamily {α : Type} : List α → Finset (Finset α) := by
  classical
  exact fun l => l.foldr (fun a F => F ∪ F.image (insert a)) {∅}

theorem mem_subsetFamily {α : Type} (l : List α) (s : Finset α) :
    s ∈ subsetFamily l ↔ ∀ x ∈ s, x ∈ l := by
  classical
  induction l generalizing s with
  | nil => simp [subsetFamily, Finset.ext_iff]
  | cons a l ih =>
    change s ∈ subsetFamily l ∪ (subsetFamily l).image (insert a) ↔ _
    simp only [Finset.mem_union, Finset.mem_image, List.mem_cons]
    constructor
    · rintro (h | ⟨s',h,rfl⟩) x hx
      · exact Or.inr ((ih s).mp h x hx)
      · rcases Finset.mem_insert.mp hx with h' | h'
        · exact Or.inl h'
        · exact Or.inr ((ih s').mp h x h')
    · intro h
      by_cases ha : a ∈ s
      · right
        refine ⟨s.erase a, (ih _).mpr ?_, Finset.insert_erase ha⟩
        intro x hx
        exact (h x (Finset.mem_of_mem_erase hx)).resolve_left (Finset.ne_of_mem_erase hx)
      · left
        exact (ih _).mpr (fun x hx => (h x hx).resolve_left (fun e => ha (e ▸ hx)))

noncomputable def selectionSets (t : Tree) : Finset (Selection t) := subsetFamily (leafList t)

@[simp] theorem mem_selectionSets (t : Tree) (S : Selection t) : S ∈ selectionSets t :=
  (mem_subsetFamily _ _).mpr (fun p _ => mem_leafList t p)

/-- Occupied child positions, in their host order. This retains each position
separately and discard order when comparing the resulting rooted shape. -/
def occupiedSlots {m : Nat} (r : Fin m → Option Tree) : List (Fin m) :=
  (List.ofFn (id : Fin m → Fin m)).filter (fun i => (r i).isSome)

@[simp] theorem mem_occupiedSlots {m : Nat} {r : Fin m → Option Tree} {i : Fin m} :
    i ∈ occupiedSlots r ↔ (r i).isSome := by simp [occupiedSlots, List.mem_ofFn]

/-- Join the surviving branches. An empty union induces nothing. A unique
occupied child induces its own restricted tree, suppressing the unary root. -/
def restrictRoot {m : Nat} (r : Fin m → Option Tree) : Option Tree :=
  match occupiedSlots r with
  | [] => none
  | [i] => r i
  | i :: j :: l =>
      some (.node (l.length+2) fun k => (r ((i :: j :: l).get k)).getD .leaf)

noncomputable def restrict : (t : Tree) → Selection t → Option Tree := by
  classical
  exact fun t => t.rec (motive := fun u => Selection u → Option Tree)
    (fun s => if PUnit.unit ∈ s then some .leaf else none)
    (fun _ _ rec s => restrictRoot fun i => rec i (sectionAt s i))

@[simp] theorem restrict_leaf (s : Selection .leaf) : restrict .leaf s =
    if PUnit.unit ∈ s then some .leaf else none := by classical rfl

theorem restrict_node {m : Nat} (ch : Fin m → Tree) (s : Selection (.node m ch)) :
    restrict (.node m ch) s = restrictRoot (fun i => restrict (ch i) (sectionAt s i)) := rfl

def Matches (p : Tree) (r : Option Tree) : Prop := ∃ u, r = some u ∧ SameShape p u

noncomputable def copies (p t : Tree) : Nat := by
  classical exact ((selectionSets t).filter fun s => Matches p (restrict t s)).card

end Dary
