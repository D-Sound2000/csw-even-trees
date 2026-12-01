import Dary.LeafSingle

namespace Dary

/-- Reassemble a list of nonempty restrictions and suppress unary roots. -/
def joinList : List Tree → Option Tree
  | [] => none
  | [u] => some u
  | a :: b :: l => some (.node (l.length+2) ((a :: b :: l).get))

theorem occupied_getD_some {m : Nat} {r : Fin m → Option Tree} {i : Fin m}
    (h : i ∈ occupiedSlots r) : r i = some ((r i).getD .leaf) := by
  have hi := mem_occupiedSlots.mp h
  cases hh : r i <;> simp_all

theorem filterMap_as_occupied {α : Type*} (l : List α) (r : α → Option Tree) :
    l.filterMap r = (l.filter fun i => (r i).isSome).map fun i => (r i).getD .leaf := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : r i <;> simp [h, ih]

theorem node_eq_of_ofFn {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree}
    (h : List.ofFn f = List.ofFn g) : Tree.node m f = .node n g := by
  have hh : m = n := by simpa using congrArg List.length h
  subst n
  congr 1
  funext i
  have he := congrArg (fun l : List Tree => l[i.val]?) h
  simpa [List.getElem?_ofFn, i.isLt] using he

theorem restrictRoot_joinList {m : Nat} (r : Fin m → Option Tree) :
    restrictRoot r = joinList ((List.ofFn (id : Fin m → Fin m)).filterMap r) := by
  rw [filterMap_as_occupied]
  change restrictRoot r = joinList ((occupiedSlots r).map fun i => (r i).getD .leaf)
  cases hh : occupiedSlots r with
  | nil => simp [restrictRoot, hh, joinList]
  | cons i ys =>
    cases ys with
    | nil =>
      simp only [restrictRoot, hh, List.map_cons, List.map_nil, joinList]
      exact occupied_getD_some (by simp [hh])
    | cons j ys =>
      simp only [restrictRoot, hh, List.map_cons, joinList, List.length_map]
      apply congrArg some
      apply node_eq_of_ofFn
      apply List.ext_getElem <;> simp [List.get_eq_getElem, List.getElem_cons]

theorem filterMap_after_filter {α β : Type*} (l : List α) (p : α → Bool) (f : α → Option β)
    (h : ∀ i, p i = false → f i = none) : (l.filter p).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hh : p i <;> cases he : f i <;> simp_all

/-- Reindexing the root by the surviving slots commutes with a second
restriction. Every position removed in the first pass is empty in the second. -/
theorem restrictRoot_compact {m : Nat} (r q : Fin m → Option Tree)
    (h : ∀ i, r i = none → q i = none) :
    restrictRoot (fun k : Fin (occupiedSlots r).length => q ((occupiedSlots r).get k)) =
    restrictRoot q := by
  rw [restrictRoot_joinList, restrictRoot_joinList]
  congr 1
  have hh : (List.ofFn (id : Fin (occupiedSlots r).length → Fin (occupiedSlots r).length)).map
      (occupiedSlots r).get = occupiedSlots r := by
    simp only [map_ofFn_eq, id_eq]
    apply List.ext_getElem <;> simp [List.get_eq_getElem]
  change (List.ofFn id).filterMap (q ∘ (occupiedSlots r).get) = _
  rw [← List.filterMap_map, hh]
  apply filterMap_after_filter
  intro j hj
  exact h j (by cases e : r j <;> simp_all)

theorem restrictRoot_many {m : Nat} (r : Fin m → Option Tree) (h : 2 ≤ (occupiedSlots r).length) :
    restrictRoot r = some (.node (occupiedSlots r).length
      (fun k => (r ((occupiedSlots r).get k)).getD .leaf)) := by
  cases e : occupiedSlots r with
  | nil => simp [e] at h
  | cons a l => cases l <;> simp_all [restrictRoot]

/-- Restriction never creates a forbidden outdegree. -/
theorem arity_restrict {d : Nat} {t : Tree} (ht : Arity d t) {s : Selection t} {u : Tree}
    (hu : restrict t s = some u) : Arity d u := by
  induction t generalizing u with
  | leaf =>
    rw [restrict_leaf] at hu
    split at hu <;> cases hu
    trivial
  | node m ch ih =>
    let r := fun i => restrict (ch i) (sectionAt s i)
    change restrictRoot r = some u at hu
    have hslot : ∀ i ∈ occupiedSlots r, Arity d ((r i).getD .leaf) :=
      fun i hi => ih i (ht.2.2 i) (occupied_getD_some hi)
    have hlen : (occupiedSlots r).length ≤ m := by
      simpa only [List.length_ofFn] using List.length_filter_le (fun i => (r i).isSome)
        (List.ofFn (id : Fin m → Fin m))
    cases he : occupiedSlots r with
    | nil => simp [restrictRoot, he] at hu
    | cons i l =>
      cases l with
      | nil =>
        simp only [restrictRoot, he] at hu
        exact ih i (ht.2.2 i) hu
      | cons j l =>
        simp only [restrictRoot, he, Option.some.injEq] at hu
        subst u
        exact ⟨by omega, by simpa [he] using hlen.trans ht.2.1, fun k =>
          hslot _ (by rw [he]; exact List.get_mem (i :: j :: l) k)⟩

end Dary
