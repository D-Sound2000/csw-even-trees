import CSW.Assembly
import CSW.RatioErrors

namespace CSW

/-- The finite extremal statement of Czabarka, Székely and Wagner, Conjecture 1. -/
theorem finite_even_tree_extremality : CSWConjecture1 := by
  apply conjecture_of_restoration
  intro H smaller j n hj jH hn _
  exact Growth.crossing_gap_error j n hj hn (fun s hs sj => smaller s hs (by omega))

/-- Expanded source-facing statement. Occurrences are distinct host leaf subsets
and induced shapes are compared up to independent swaps of children. -/
theorem balanced_extremality (k n : Nat) (hk : 0 < k) (hkn : k ≤ n)
    (T : Tree) (hT : leaves T = n) :
    copies (evenTree k hk) T ≤
      copies (evenTree k hk) (evenTree n (Nat.lt_of_lt_of_le hk hkn)) :=
  finite_even_tree_extremality k n hk hkn T hT

#print axioms CSW.finite_even_tree_extremality
#print axioms CSW.balanced_extremality

end CSW
