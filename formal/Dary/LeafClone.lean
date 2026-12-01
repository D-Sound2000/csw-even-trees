import Dary.LeafGraft
import Dary.LeafIncidence
import Mathlib.Data.Sigma.Basic

namespace Dary
noncomputable section
open Classical

/-- Replace just the distinguished leaf by a two-leaf cherry. -/
def cloneBranch {t : Tree} (x y : LeafPos t) : Tree := if y = x then star 2 else .leaf

def clone (t : Tree) (x : LeafPos t) : Tree := graft t (cloneBranch x)

theorem arity_clone {d : Nat} (hd : 2 ≤ d) (t : Tree) (ht : Arity d t) (x : LeafPos t) :
    Arity d (clone t x) := by
  apply arity_graft t ht
  intro y
  unfold cloneBranch
  split
  · exact ⟨by decide, hd, fun _ => trivial⟩
  · trivial

private theorem sum_bump {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (l.map fun a => if a = x then 2 else 1).sum = l.length + l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = x <;> simp_all [List.count_cons, beq_iff_eq] <;> omega

@[simp] theorem leaves_clone (t : Tree) (x : LeafPos t) : leaves (clone t x) = leaves t + 1 := by
  have h x' : leaves (cloneBranch x x') = (if x' = x then 2 else 1) := by
    by_cases he : x' = x <;> simp [cloneBranch, he, leaves, star, ofFn_const]
  rw [clone, leaves_graft]
  simp only [h, sum_bump, leafList_length, List.count_eq_one_of_mem (leafList_nodup t) (mem_leafList t x)]

def cloneChoice {t : Tree} (x : LeafPos t) (b : Fin 2) (y : LeafPos t) :
    LeafPos (cloneBranch x y) :=
  if h : y = x then cast (congrArg LeafPos (show star 2 = cloneBranch x y by simp [cloneBranch,h]))
    (⟨b,PUnit.unit⟩ : LeafPos (star 2))
  else cast (congrArg LeafPos (show Tree.leaf = cloneBranch x y by simp [cloneBranch,h])) PUnit.unit

theorem cloneChoices_ne {t : Tree} (x : LeafPos t) :
    cloneChoice x 0 x ≠ cloneChoice x 1 x := by
  simp [cloneChoice, cloneBranch]
  intro h
  have he := congrArg Sigma.fst h
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem clone_rep_ne {t : Tree} (x y : LeafPos t) :
    graftLift t (cloneBranch x) (cloneChoice x 0) y ≠
    graftLift t (cloneBranch x) (cloneChoice x 1) x := by
  intro he
  have hs := congrArg (graftEquiv t (cloneBranch x)) he
  simp only [graftEquiv_lift] at hs
  have hy := congrArg Sigma.fst hs
  change y = x at hy
  subst y
  exact cloneChoices_ne x (@sigma_mk_injective (LeafPos t) (fun y => LeafPos (cloneBranch x y)) x _ _ hs)

/-- Copies not using the marked leaf lift once, and those using it have at
least two independent lifts. The two families below have disjoint images. -/
theorem copies_clone (p t : Tree) (x : LeafPos t) :
    copies p t + (hits p t x).card ≤ copies p (clone t x) := by
  let e := fun b : Fin 2 => graftLift t (cloneBranch x) (cloneChoice x b)
  let A := (copySets p t).image (Finset.map (e 0))
  let B := (hits p t x).image (Finset.map (e 1))
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hA hB
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hA
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hB
    have hx := (Finset.mem_filter.mp hu).2
    have hm : e 1 x ∈ s.map (e 0) := (hs.trans he.symm) ▸ Finset.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hm
    exact clone_rep_ne x y hy
  have hlift (b : Fin 2) (s : Selection t) (h : s ∈ copySets p t) :
      s.map (e b) ∈ copySets p (clone t x) := by
    rw [mem_copySets]
    change Matches p (restrict (graft t (cloneBranch x)) (s.map (graftLift t (cloneBranch x) (cloneChoice x b))))
    rw [restrict_graft_lift]
    exact (mem_copySets _ _ _).mp h
  have hsub : A ∪ B ⊆ copySets p (clone t x) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      exact hlift 0 s hs
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      exact hlift 1 s (Finset.mem_filter.mp hs).1
  have h := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdis,
    show A.card = copies p t from (Finset.card_image_of_injective _ (Finset.map_injective _)).trans rfl,
    show B.card = (hits p t x).card from Finset.card_image_of_injective _ (Finset.map_injective _),
    card_copySets] at h

/-- A bound B on all admissible hosts with one more leaf implies the cloning
growth inequality. Only hosts of this single size and the given pattern enter. -/
theorem cloning_growth {d : Nat} (hd : 2 ≤ d) (p t : Tree) (ht : Arity d t) (B : Nat)
    (hb : ∀ u, Arity d u → leaves u = leaves t + 1 → copies p u ≤ B) :
    (leaves t + leaves p) * copies p t ≤ leaves t * B := by
  have h := mass_le_nat (leafList t)
    (fun x => copies p t + (hits p t x).card) (fun _ => B)
    (fun x _ => (copies_clone p t x).trans (hb _ (arity_clone hd t ht x) (leaves_clone t x)))
  rwa [mass_add_nat (leafList t) (fun _ => copies p t) (fun x => (hits p t x).card),
    mass_const_nat, mass_const_nat, total_hits, leafList_length, ← Nat.add_mul] at h

end
end Dary
