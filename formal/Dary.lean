import Dary.Nonternary
import Dary.SourceSelections
import Dary.TernaryVerified

namespace Dary

/-- Conjecture 1.1 on its finite density domain. A copy is counted once per
leaf subset inducing the given unordered rooted tree. -/
theorem finite_even_tree_extremality (d n k : Nat) (hd : 2≤d) (hk : 0<k) (hkn : k≤n)
    (T : Tree) (valid : Arity d T) (size : leaves T=n) :
    copies (evenTree d k hd hk) T ≤ copies (evenTree d k hd hk) (evenTree d n hd (by omega)) :=
  Root.Coverage.all_source Root.Triple.bounded_verified Root.Coverage.ternary_base_verified
    Root.Coverage.tail_verified Root.Coverage.ternary_low_verified Root.Coverage.other_low_verified
    d n k hd hk hkn T valid size

/-- The even host attains the greatest density among all admissible hosts of
this size. Other hosts can attain the same value. -/
theorem paper_conjecture_1_1 : PaperDensityExtremality :=
  finiteExtremality_iff_paperDensity.mp finite_even_tree_extremality

/-- The leaf-subset version also includes target sizes above the host size. -/
theorem induced_subset_extremality {d k n : Nat} (hd : 2≤d) (hk : 0<k) (hn : 0<n)
    (T : Tree) (valid : Arity d T) (size : leaves T=n) :
    (inducingSubsets (evenTree d k hd hk) T k).card ≤
      (inducingSubsets (evenTree d k hd hk) (evenTree d n hd hn) k).card :=
  fixed_subsets_of_count finite_even_tree_extremality hd hk hn T valid size

end Dary
