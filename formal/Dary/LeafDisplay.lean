import Dary.TreeCompact
import Mathlib.Data.Sigma.Basic

namespace Dary
noncomputable section
open Classical

/-- A display identifies the leaves of an induced tree with exactly the
selected positions and commutes with subsequent restrictions. -/
structure Display (u t : Tree) (s : Selection t) where
  embed : LeafPos u ↪ LeafPos t
  support : ∀ y, y ∈ s ↔ ∃ x, embed x = y
  lift : ∀ a : Selection u, restrict t (a.map embed) = restrict u a

def prefixLeaf {m : Nat} (ch : Fin m → Tree) (i : Fin m) : LeafPos (ch i) ↪ LeafPos (.node m ch) :=
  ⟨@Sigma.mk (Fin m) (fun j => LeafPos (ch j)) i,
    @sigma_mk_injective (Fin m) (fun j => LeafPos (ch j)) i⟩

theorem sectionAt_prefix_eq {m : Nat} (ch : Fin m → Tree) (i : Fin m) (a : Selection (ch i)) :
    sectionAt (a.map (prefixLeaf ch i)) i = a := by
  ext y
  rw [mem_sectionAt, Finset.mem_map]
  exact ⟨fun ⟨x,hx,he⟩ => (@sigma_mk_injective _ (fun j => LeafPos (ch j)) i _ _ he) ▸ hx,
    fun hy => ⟨y,hy,rfl⟩⟩

theorem sectionAt_prefix_ne {m : Nat} (ch : Fin m → Tree) (i : Fin m) (a : Selection (ch i))
    {j : Fin m} (h : j ≠ i) : sectionAt (a.map (prefixLeaf ch i)) j = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨_,_,he⟩ := Finset.mem_map.mp (mem_sectionAt.mp hy)
  exact h (congrArg Sigma.fst he).symm

theorem restrict_prefix {m : Nat} (ch : Fin m → Tree) (i : Fin m) (a : Selection (ch i)) :
    restrict (.node m ch) (a.map (prefixLeaf ch i)) = restrict (ch i) a := by
  rw [restrict_node, restrictRoot_one_slot i, sectionAt_prefix_eq]
  intro j hj
  rw [sectionAt_prefix_ne ch i a hj, restrict_empty]

/-- The only surviving child keeps its position prefix when the root is suppressed. -/
def displayOne {m : Nat} (ch : Fin m → Tree) (s : Selection (.node m ch)) (i : Fin m)
    (h : ∀ j, j ≠ i → sectionAt s j = ∅) {u : Tree} (C : Display u (ch i) (sectionAt s i)) :
    Display u (.node m ch) s where
  embed := C.embed.trans (prefixLeaf ch i)
  support := by
    rintro ⟨j,y⟩
    constructor
    · intro hy
      have hh := mem_sectionAt.mpr hy
      have hji : j = i := by by_contra he; simp [h _ he] at hh
      subst j
      obtain ⟨z,hz⟩ := (C.support y).mp hh
      exact ⟨z,congrArg (Sigma.mk i) hz⟩
    · rintro ⟨z,hz⟩
      change (⟨i,C.embed z⟩ : LeafPos (.node m ch)) = ⟨j,y⟩ at hz
      cases hz
      exact mem_sectionAt.mp ((C.support _).mpr ⟨z,rfl⟩)
  lift := fun a => by rw [← Finset.map_map, restrict_prefix, C.lift]

/-- Inject child positions first, then the leaf path within each child. -/
def branchEmbed {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree} (e : Fin m ↪ Fin n)
    (E : ∀ i, LeafPos (f i) ↪ LeafPos (g (e i))) :
    LeafPos (.node m f) ↪ LeafPos (.node n g) where
  toFun := fun ⟨i,x⟩ => ⟨e i, E i x⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : e i = e j := congrArg Sigma.fst h
    obtain rfl := e.injective he
    have hy := @sigma_mk_injective _ (fun k => LeafPos (g k)) (e i) _ _ h
    exact congrArg (Sigma.mk i) ((E i).injective hy)

theorem sectionAt_branch_eq {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree}
    (e : Fin m ↪ Fin n) (E : ∀ i, LeafPos (f i) ↪ LeafPos (g (e i)))
    (a : Selection (.node m f)) (i : Fin m) :
    sectionAt (a.map (branchEmbed e E)) (e i) = (sectionAt a i).map (E i) := by
  ext x
  rw [mem_sectionAt, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨j,y⟩,hy,he⟩
    have he' : e j = e i := congrArg Sigma.fst he
    obtain rfl := e.injective he'
    exact ⟨y,mem_sectionAt.mpr hy,@sigma_mk_injective _ (fun k => LeafPos (g k)) _ _ _ he⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨i,y⟩,mem_sectionAt.mp hy,rfl⟩

theorem sectionAt_branch_missing {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree}
    (e : Fin m ↪ Fin n) (E : ∀ i, LeafPos (f i) ↪ LeafPos (g (e i)))
    (a : Selection (.node m f)) (j : Fin n) (h : ∀ i, e i ≠ j) :
    sectionAt (a.map (branchEmbed e E)) j = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨⟨i,_⟩,_,he⟩ := Finset.mem_map.mp (mem_sectionAt.mp hy)
  exact h i (congrArg Sigma.fst he)

def occupiedEmbed {m : Nat} (r : Fin m → Option Tree) : Fin (occupiedSlots r).length ↪ Fin m :=
  ⟨(occupiedSlots r).get, List.nodup_iff_injective_get.mp (nodup_occupiedSlots r)⟩

/-- Multiple surviving children embed by their original occupied slots. -/
def displayMany {m : Nat} (ch : Fin m → Tree) (s : Selection (.node m ch))
    (r : Fin m → Option Tree) (hr : ∀ i, r i = restrict (ch i) (sectionAt s i))
    (C : ∀ i : Fin (occupiedSlots r).length,
      Display ((r (occupiedEmbed r i)).getD .leaf) (ch (occupiedEmbed r i))
        (sectionAt s (occupiedEmbed r i))) :
    Display (.node (occupiedSlots r).length (fun i => (r (occupiedEmbed r i)).getD .leaf))
      (.node m ch) s where
  embed := branchEmbed (occupiedEmbed r) (fun i => (C i).embed)
  support := by
    rintro ⟨j,y⟩
    constructor
    · intro hy
      have hs : y ∈ sectionAt s j := mem_sectionAt.mpr hy
      have hj : j ∈ occupiedSlots r := by
        apply mem_occupiedSlots.mpr
        cases he : r j with
        | none =>
          rw [hr, restrict_none_iff_empty] at he
          simp [he] at hs
        | some _ => rfl
      obtain ⟨i,hi⟩ := List.get_of_mem hj
      change occupiedEmbed r i = j at hi
      subst j
      obtain ⟨x,hx⟩ := ((C i).support _).mp hs
      exact ⟨⟨i,x⟩,congrArg (Sigma.mk _) hx⟩
    · rintro ⟨⟨i,x⟩,he⟩
      change (⟨occupiedEmbed r i,(C i).embed x⟩ : LeafPos (.node m ch)) = ⟨j,y⟩ at he
      cases he
      exact mem_sectionAt.mp (((C i).support _).mpr ⟨x,rfl⟩)
  lift := by
    intro a
    let e := occupiedEmbed r
    let E := fun i => (C i).embed
    let q := fun j => restrict (ch j) (sectionAt (a.map (branchEmbed e E)) j)
    change restrictRoot q = restrictRoot _
    rw [← restrictRoot_compact r q]
    · congr 1
      funext i
      change restrict (ch (e i)) (sectionAt (a.map (branchEmbed e E)) (e i)) = _
      rw [sectionAt_branch_eq, (C i).lift]
      rfl
    · intro j hj
      have hmiss : ∀ i, e i ≠ j := by
        intro i he
        have hh := List.get_mem (occupiedSlots r) i
        change e i ∈ occupiedSlots r at hh
        rw [he, mem_occupiedSlots, hj] at hh
        contradiction
      dsimp only [q]
      rw [sectionAt_branch_missing e E a j hmiss, restrict_empty]

/-- Every selection in an induced subtree lifts to the same induced subtree
on the corresponding original positions. -/
theorem display_restrict (t : Tree) (s : Selection t) {u : Tree} (hu : restrict t s = some u) :
    Nonempty (Display u t s) := by
  induction t generalizing u with
  | leaf =>
    rw [restrict_leaf] at hu
    split at hu
    · rename_i h
      cases hu
      exact ⟨⟨Function.Embedding.refl _, fun y => by cases y; simp [h], by simp⟩⟩
    · contradiction
  | node m ch ih =>
    let r := fun i => restrict (ch i) (sectionAt s i)
    change restrictRoot r = some u at hu
    by_cases hlen : 2 ≤ (occupiedSlots r).length
    · rw [restrictRoot_many r hlen, Option.some.injEq] at hu
      subst u
      exact ⟨displayMany ch s r (fun _ => rfl) (fun i => Classical.choice
        (ih ((occupiedSlots r).get i) _ (occupied_getD_some (List.get_mem _ i))))⟩
    · cases he : occupiedSlots r with
      | nil => simp [restrictRoot, he] at hu
      | cons i l =>
        cases l with
        | cons j l => simp [he] at hlen
        | nil =>
          simp only [restrictRoot, he] at hu
          apply Nonempty.intro (displayOne ch s i ?_ (Classical.choice (ih i _ hu)))
          intro j hj
          apply (restrict_none_iff_empty _ _).mp
          change r j = none
          have hm : j ∉ occupiedSlots r := by simp [he,hj]
          simpa using hm

end
end Dary
