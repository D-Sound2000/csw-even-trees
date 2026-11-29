import CSW.Conformance
import CSW.Theorem
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite leaf subsets and finite host maxima

These corollaries express the original count and conjecture using Mathlib
finite sets. The two-element host-family case recovers the original universal
comparison, so taking finite suprema gives an equivalent statement.
-/

namespace CSW.MathlibInterface

open CSW.Subsets

/-- The actual finite set of selected positions; child tags distinguish equal branches. -/
noncomputable def leafSet (t : Tree) (m : Mask t) : Finset (LeafPos t) := by
  classical
  exact ((positions t).filter (member t m)).toFinset

theorem mem_leafSet (t : Tree) (m : Mask t) (i : LeafPos t) :
    i ∈ leafSet t m ↔ member t m i = true := by
  classical
  simp [leafSet, mem_positions]

theorem card_leafSet (t : Tree) (m : Mask t) :
    (leafSet t m).card = subsetCard t m := by
  classical
  rw [leafSet, List.toFinset_card_of_nodup (List.Pairwise.filter _ (nodup_positions t))]
  exact List.countP_eq_length_filter.symm

theorem leafSet_injective (t : Tree) : Function.Injective (leafSet t) := by
  intro a b h
  calc
    a = ofCharacteristic t (member t a) := (ofCharacteristic_member t a).symm
    _ = ofCharacteristic t (member t b) := by
      apply congrArg (ofCharacteristic t)
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [← mem_leafSet, ← mem_leafSet, h]
    _ = b := ofCharacteristic_member t b

noncomputable def maskOfLeafSet (t : Tree) (s : Finset (LeafPos t)) : Mask t := by
  classical
  exact ofCharacteristic t (fun i => decide (i ∈ s))

theorem leafSet_maskOfLeafSet (t : Tree) (s : Finset (LeafPos t)) :
    leafSet t (maskOfLeafSet t s) = s := by
  classical
  apply Finset.ext
  intro i
  simp [mem_leafSet, maskOfLeafSet, member_ofCharacteristic]

theorem maskOfLeafSet_leafSet (t : Tree) (m : Mask t) : maskOfLeafSet t (leafSet t m) = m :=
  leafSet_injective t (leafSet_maskOfLeafSet t _)

/-- Each successful subset occurs as an element of a finite set of finite leaf sets. -/
noncomputable def successfulLeafSets (p t : Tree) : Finset (Finset (LeafPos t)) := by
  classical
  exact (copySubsets p t).toFinset.image (leafSet t)

theorem mem_successfulLeafSets (p t : Tree) (s : Finset (LeafPos t)) :
    s ∈ successfulLeafSets p t ↔ s.card = leaves p ∧
      ∃ u, Induces t (maskOfLeafSet t s) (some u) ∧ sameShape p u = true := by
  classical
  simp only [successfulLeafSets, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [card_leafSet, maskOfLeafSet_leafSet]
    exact (mem_copySubsets_iff p t m).mp hm
  · rintro ⟨hc, hm⟩
    have h := card_leafSet t (maskOfLeafSet t s)
    rw [leafSet_maskOfLeafSet] at h
    exact ⟨maskOfLeafSet t s,
      (mem_copySubsets_iff p t _).mpr ⟨h.symm.trans hc, hm⟩, leafSet_maskOfLeafSet t s⟩

theorem card_successfulLeafSets (p t : Tree) : (successfulLeafSets p t).card = copies p t := by
  classical
  rw [successfulLeafSets, Finset.card_image_of_injective _ (leafSet_injective t),
    List.toFinset_card_of_nodup (nodup_copySubsets p t), copies_eq_subset_cardinality]

/-- Every finite collection of n-leaf hosts containing Eₙ attains this value. -/
def FiniteHostMaximum : Prop :=
  ∀ (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) (hosts : Finset Tree),
    (∀ t ∈ hosts, leaves t = n) →
    evenTree n (Nat.lt_of_lt_of_le hk hkn) ∈ hosts →
    hosts.sup (copies (evenTree k hk)) =
      copies (evenTree k hk) (evenTree n (Nat.lt_of_lt_of_le hk hkn))

theorem finiteHostMaximum_of_conjecture (c : CSWConjecture1) : FiniteHostMaximum := by
  intro k n hk hkn hosts hall hmem
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro t ht
    exact c k n hk hkn t (hall t ht)
  · exact Finset.le_sup hmem

theorem conjecture_iff_finiteHostMaximum : CSWConjecture1 ↔ FiniteHostMaximum := by
  refine ⟨finiteHostMaximum_of_conjecture, ?_⟩
  intro h k n hk hkn t ht
  let e := evenTree n (Nat.lt_of_lt_of_le hk hkn)
  let hosts : Finset Tree := {t, e}
  have hall : ∀ a ∈ hosts, leaves a = n := by
    intro a ha
    have hcases : a = t ∨ a = e := by simpa [hosts] using ha
    rcases hcases with rfl | rfl
    · exact ht
    · exact leaves_evenTree _ _
  have he : e ∈ hosts := by simp [hosts]
  have hm := h k n hk hkn hosts hall he
  rw [← hm]
  apply Finset.le_sup
  simp [hosts]

/-- Unrestricted finite extremality expressed entirely through cardinalities of
finite sets of subsets of the two hosts' own leaf positions. -/
theorem successfulLeafSets_card_le (k n : Nat) (hk : 0 < k) (hkn : k ≤ n)
    (t : Tree) (ht : leaves t = n) :
    (successfulLeafSets (evenTree k hk) t).card ≤
      (successfulLeafSets (evenTree k hk) (evenTree n (Nat.lt_of_lt_of_le hk hkn))).card := by
  simpa only [card_successfulLeafSets] using balanced_extremality k n hk hkn t ht

/-- The even host realizes the maximum in every finite family that contains it. -/
theorem finiteHostMaximum : FiniteHostMaximum :=
  finiteHostMaximum_of_conjecture finite_even_tree_extremality

#print axioms CSW.MathlibInterface.successfulLeafSets_card_le
#print axioms CSW.MathlibInterface.finiteHostMaximum

end CSW.MathlibInterface
