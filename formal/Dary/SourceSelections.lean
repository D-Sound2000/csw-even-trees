import Dary.SourceDensity
import Dary.LeafSize

namespace Dary

/-- The finite set in the counting convention of Conjecture 1.1. Its elements
have a fixed cardinality and carry no choice of an isomorphism. -/
noncomputable def inducingSubsets (target host : Tree) (k : Nat) : Finset (Selection host) := by
  classical
  exact (selectionSets host).filter fun S=>
    S.card=k ∧ ∃ U, restrict host S=some U ∧ SameShape target U

theorem mem_inducingSubsets {target host : Tree} (k : Nat) (S : Selection host) :
    S∈inducingSubsets target host k ↔ S.card=k ∧ ∃ U, restrict host S=some U ∧ SameShape target U := by
  classical
  simp [inducingSubsets]

theorem card_inducingSubsets (target host : Tree) :
    (inducingSubsets target host (leaves target)).card=copies target host := by
  classical
  unfold inducingSubsets copies
  congr 1
  ext S
  simp only [Finset.mem_filter,mem_selectionSets,true_and]
  exact ⟨fun h=>h.2,fun h=>⟨matches_card h,h⟩⟩

/-- Explicitly fixed-size leaf subsets give the same paper theorem as copies.
For target sizes above the host size, both cardinalities are zero. -/
theorem fixed_subsets_of_count (claim : FiniteExtremality) {d k n : Nat} (hd : 2≤d)
    (hk : 0<k) (hn : 0<n) (T : Tree) (valid : Arity d T) (size : leaves T=n) :
    (inducingSubsets (evenTree d k hd hk) T k).card ≤
      (inducingSubsets (evenTree d k hd hk) (evenTree d n hd hn) k).card := by
  let p := evenTree d k hd hk
  have sz : leaves p=k := leaves_evenTree d k hd hk
  change (inducingSubsets p T k).card≤(inducingSubsets p (evenTree d n hd hn) k).card
  conv_lhs => rw [←sz,card_inducingSubsets]
  conv_rhs => rw [←sz,card_inducingSubsets]
  by_cases h : k≤n
  · exact claim d n k hd hk h T valid size
  · have zeros := counts_outside_density_domain hd hn (Nat.lt_of_not_ge h) T size
    exact le_of_eq (zeros.1.trans zeros.2.symm)

end Dary
