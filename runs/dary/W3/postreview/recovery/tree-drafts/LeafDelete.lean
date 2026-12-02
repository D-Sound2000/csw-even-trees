import Dary.LeafDisplay
import Dary.LeafIncidence

namespace Dary
noncomputable section
open Classical

/-- Pull a subset of the host back along the leaf injection of an induced subtree. -/
def Display.pull {u t : Tree} {s : Selection t} (C : Display u t s) (b : Selection t) :
    Selection u := (positions u).filter fun x => C.embed x ∈ b

theorem Display.map_pull {u t : Tree} {s : Selection t} (C : Display u t s)
    (b : Selection t) (h : b ⊆ s) : (C.pull b).map C.embed = b := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,rfl⟩ := (C.support y).mp (h hy)
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨mem_positions u _,hy⟩,rfl⟩

theorem Display.restrict_pull {u t : Tree} {s : Selection t} (C : Display u t s)
    (b : Selection t) (h : b ⊆ s) : restrict u (C.pull b) = restrict t b := by
  rw [← C.lift, C.map_pull b h]

/-- Every source copy avoiding the deleted leaf appears in the tree induced
by all remaining leaves. Distinct avoiding subsets have distinct pullbacks. -/
theorem copies_delete {p t u : Tree} (x : LeafPos t)
    (h : restrict t ((positions t).erase x) = some u) :
    (misses p t x).card ≤ copies p u := by
  let C := Classical.choice (display_restrict _ _ h)
  have hsub (a : Selection t) (ha : a ∈ misses p t x) : a ⊆ (positions t).erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp ha).2 (e ▸ hy),mem_positions t _⟩
  have himg : (misses p t x).image C.pull ⊆ copySets p u := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [mem_copySets, C.restrict_pull a (hsub a ha)]
    exact (mem_copySets _ _ _).mp (Finset.mem_filter.mp ha).1
  have hinj : Set.InjOn C.pull (↑(misses p t x) : Set (Selection t)) := by
    intro a ha b hb he
    have hh := congrArg (Finset.map C.embed) he
    simpa only [C.map_pull a (hsub _ ha), C.map_pull b (hsub _ hb)] using hh
  simpa only [Finset.card_image_of_injOn hinj,card_copySets] using Finset.card_le_card himg

/-- The deletion average under an arbitrary uniform upper bound on the
(N-1)-leaf class. The pattern and the larger original host are unrestricted. -/
theorem deletion_growth {d : Nat} (p t : Tree) (ht : Arity d t) (hn : 2 ≤ leaves t) (B : Nat)
    (hb : ∀ u, Arity d u → leaves u = leaves t - 1 → copies p u ≤ B) :
    (leaves t - leaves p) * copies p t ≤ leaves t * B := by
  have bound (x : LeafPos t) : (misses p t x).card ≤ B := by
    let a := (positions t).erase x
    have hc : a.card = leaves t - 1 := by
      rw [show a = (positions t).erase x by rfl, Finset.card_erase_of_mem (mem_positions t x),positions_card]
    cases h : restrict t a with
    | none =>
      have h0 := (restrict_none_iff_empty _ _).mp h
      simp [h0] at hc
      omega
    | some u =>
      exact (copies_delete x h).trans (hb u (arity_restrict ht h) ((leaves_restrict h).trans hc))
  have hh := mass_le_nat (leafList t) (fun x => (misses p t x).card) (fun _ => B) (fun x _ => bound x)
  rwa [total_misses, mass_const_nat, leafList_length] at hh

end
end Dary
