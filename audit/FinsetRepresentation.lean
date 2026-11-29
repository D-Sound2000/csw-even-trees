import CSW
open CSW CSW.Subsets CSW.MathlibInterface

example (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) (e : Tree) (he : IsEven e)
    (hes : leaves e = n) (hosts : Finset Tree) (hall : ∀ t ∈ hosts, leaves t = n)
    (hin : e ∈ hosts) :
    hosts.sup (fun t => (successfulLeafSets (evenTree k hk) t).card) =
      (successfulLeafSets (evenTree k hk) e).card := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro t ht
    simp only [card_successfulLeafSets]
    have hs : sameShape e (evenTree n (Nat.lt_of_lt_of_le hk hkn)) = true := by
      simpa only [hes] using sameShape_evenTree_of_isEven e he
    exact (balanced_extremality k n hk hkn t (hall t ht)).trans_eq (copies_congr_host _ hs).symm
  · exact Finset.le_sup (f := fun t : Tree => (successfulLeafSets (evenTree k hk) t).card) hin

#print FiniteHostMaximum
#check mem_successfulLeafSets
#print axioms leafSet_maskOfLeafSet
#print axioms maskOfLeafSet_leafSet
#print axioms card_successfulLeafSets
#print axioms conjecture_iff_finiteHostMaximum
#print axioms successfulLeafSets_card_le
#print axioms finiteHostMaximum
