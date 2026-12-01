import Dary.LeafDisplay
import Dary.LeafIncidence
import Dary.RootSource

namespace Dary
noncomputable section
open Classical

theorem fin_size_eq {m n : Nat} (e : Fin m ≃ Fin n) : m = n := by
  let A := (List.ofFn (id : Fin m → Fin m)).toFinset
  let B := (List.ofFn (id : Fin n → Fin n)).toFinset
  have hh : A.image e = B := by
    ext j
    simp [A,B,List.mem_ofFn,e.surjective j]
  have ha : A.card = m := (List.toFinset_card_of_nodup (nodup_finIndices m)).trans List.length_ofFn
  have hb : B.card = n := (List.toFinset_card_of_nodup (nodup_finIndices n)).trans List.length_ofFn
  rw [← ha, ← hb, ← hh, Finset.card_image_of_injective _ e.injective]

theorem occupied_equiv {m n : Nat} (r : Fin m → Option Tree) (q : Fin n → Option Tree)
    (e : Fin m ≃ Fin n) (h : ∀ i, (r i).isSome = (q (e i)).isSome) :
    ∃ E : Fin (occupiedSlots r).length ≃ Fin (occupiedSlots q).length,
      ∀ k, (occupiedSlots q).get (E k) = e ((occupiedSlots r).get k) := by
  have hm (i : Fin m) : i ∈ occupiedSlots r ↔ e i ∈ occupiedSlots q := by simp [h i]
  let f (k : Fin (occupiedSlots r).length) : Fin (occupiedSlots q).length :=
    Classical.choose (List.get_of_mem ((hm _).mp (List.get_mem (occupiedSlots r) k)))
  have hf k : (occupiedSlots q).get (f k) = e ((occupiedSlots r).get k) :=
    Classical.choose_spec (List.get_of_mem ((hm _).mp (List.get_mem (occupiedSlots r) k)))
  have hinj : Function.Injective f := by
    intro i j he
    apply List.nodup_iff_injective_get.mp (nodup_occupiedSlots r)
    apply e.injective
    rw [← hf, ← hf, he]
  have hsurj : Function.Surjective f := by
    intro j
    let y := (occupiedSlots q).get j
    have hy : e.symm y ∈ occupiedSlots r := (hm _).mpr (by simpa [y] using List.get_mem (occupiedSlots q) j)
    obtain ⟨k,hk⟩ := List.get_of_mem hy
    refine ⟨k,List.nodup_iff_injective_get.mp (nodup_occupiedSlots q) ?_⟩
    rw [hf, hk, e.apply_symm_apply]
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

/-- Root suppression and unordered comparison commute with arbitrary relabeling of the slots. -/
theorem optShape_reindex {m n : Nat} (r : Fin m → Option Tree) (q : Fin n → Option Tree)
    (e : Fin m ≃ Fin n) (h : ∀ i, Root.optShape (r i) = Root.optShape (q (e i))) :
    Root.optShape (restrictRoot r) = Root.optShape (restrictRoot q) := by
  have hh i : (r i).isSome = (q (e i)).isSome := by
    simpa only [Root.isSome_optShape] using congrArg Option.isSome (h i)
  obtain ⟨E,hE⟩ := occupied_equiv r q e hh
  have hlen := fin_size_eq E
  by_cases hm : 2 ≤ (occupiedSlots r).length
  · rw [restrictRoot_many r hm, restrictRoot_many q (by omega)]
    apply congrArg some
    apply Root.shape_eq_shape.mpr
    apply SameShape.node E
    intro k
    rw [hE]
    exact Root.getD_congr (h _)
  · cases hr : occupiedSlots r with
    | nil =>
      have hq : occupiedSlots q = [] := List.length_eq_zero_iff.mp (by simp [hr] at hlen; omega)
      simp [restrictRoot,hr,hq]
    | cons i l =>
      cases l with
      | cons j l => simp [hr] at hm
      | nil =>
        have hi : i ∈ occupiedSlots r := by simp [hr]
        have he i' (hi' : i' ≠ e i) : q i' = none := by
          have hn : e.symm i' ≠ i := fun h' => hi' (by rw [← h',e.apply_symm_apply])
          have hn' : e.symm i' ∉ occupiedSlots r := by simp [hr,hn]
          have hn'' : ¬ (q i').isSome := by simpa [hh] using hn'
          cases hu : q i' <;> simp_all
        rw [restrictRoot_one_slot (e i) he]
        simpa [restrictRoot,hr] using h i

/-- A rooted shape equivalence transports original leaf positions bijectively
and preserves the unordered shape of every induced subset. -/
theorem SameShape.transport {s t : Tree} (h : SameShape s t) :
    ∃ E : LeafPos s ≃ LeafPos t, ∀ a : Selection s,
      Root.optShape (restrict t (a.map E.toEmbedding)) = Root.optShape (restrict s a) := by
  induction h with
  | leaf =>
    exact ⟨Equiv.refl _, by intro a; simp⟩
  | @node m n f g e _ ih =>
    let F (i : Fin m) := Classical.choose (ih i)
    let b := branchEmbed e.toEmbedding (fun i => (F i).toEmbedding)
    have hs : Function.Surjective b := by
      rintro ⟨j,y⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      obtain ⟨x,hx⟩ := (F i).surjective y
      exact ⟨⟨i,x⟩,congrArg (Sigma.mk _) hx⟩
    let E := Equiv.ofBijective b ⟨b.injective,hs⟩
    refine ⟨E,?_⟩
    intro a
    rw [restrict_node,restrict_node]
    symm
    apply optShape_reindex _ _ e
    intro i
    change _ = Root.optShape (restrict (g (e i)) (sectionAt (a.map b) (e i)))
    rw [show sectionAt (a.map b) (e i) = (sectionAt a i).map (F i).toEmbedding from
      sectionAt_branch_eq e.toEmbedding (fun j => (F j).toEmbedding) a i]
    exact (Classical.choose_spec (ih i) _).symm

/-- Finite counts are independent of the choice of positioned representatives of both
unordered rooted shapes. -/
theorem copies_shape {p q s t : Tree} (hp : SameShape p q) (ht : SameShape s t) :
    copies p s = copies q t := by
  obtain ⟨e,h⟩ := ht.transport
  have pq := Root.shape_eq_shape.mpr hp
  have hm (a : Selection s) : a ∈ copySets p s ↔ a.map e.toEmbedding ∈ copySets q t := by
    simp only [mem_copySets,Root.matching,h,pq]
  have eqsets : (copySets p s).image (Finset.map e.toEmbedding) = copySets q t := by
    ext b
    constructor
    · rintro hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact (hm a).mp ha
    · intro hb
      let a := (positions s).filter fun y => e y ∈ b
      have ha : a.map e.toEmbedding = b := by
        ext z
        rw [Finset.mem_map]
        constructor
        · rintro ⟨x,hx,rfl⟩; exact (Finset.mem_filter.mp hx).2
        · intro hy
          exact ⟨e.symm z,Finset.mem_filter.mpr ⟨mem_positions _ _,by simpa using hy⟩,by simp⟩
      exact Finset.mem_image.mpr ⟨a,(hm a).mpr (ha ▸ hb),ha⟩
  rw [← card_copySets, ← card_copySets, ← eqsets,
    Finset.card_image_of_injective _ (Finset.map_injective _)]

end
end Dary
