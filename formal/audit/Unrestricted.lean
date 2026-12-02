import Dary
import Dary.CertFinite
import Dary.CertNormalizedAll
import Dary.CertLowAll
import Dary.CertTP2Families
import Dary.CertThirdAll

open Dary

/-- The verifier fixes the complete statement independently of the exported
theorem's type alias. The size of every internal vertex is bounded via Arity. -/
theorem Audit.original_conjecture (d : Nat) (hd : 2 ≤ d)
    (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) (host : Tree)
    (admissible : Arity d host) (size : leaves host = n) :
    copies (evenTree d k hd hk) host ≤
      copies (evenTree d k hd hk) (evenTree d n hd (by omega)) :=
  Dary.finite_even_tree_extremality d n k hd hk hkn host admissible size

theorem Audit.greatest_density (d k n : Nat) (hd : 2≤d) (hk : 1≤k) (fit : k≤n) :
    IsGreatest {q : ℚ | ∃ T : Tree, Arity d T ∧ leaves T=n ∧ q=leafDensity (evenTree d k hd hk) T}
      (leafDensity (evenTree d k hd hk) (evenTree d n hd (by omega))) :=
  Dary.paper_conjecture_1_1 d k n hd hk fit

theorem Audit.all_positive_counts (d k n : Nat) (hd : 2≤d) (hk : 1≤k) (hn : 1≤n)
    (T : Tree) (valid : Arity d T) (size : leaves T=n) :
    (inducingSubsets (evenTree d k hd hk) T k).card ≤
      (inducingSubsets (evenTree d k hd hk) (evenTree d n hd hn) k).card :=
  Dary.induced_subset_extremality hd hk hn T valid size

#print axioms Audit.original_conjecture
#print axioms Audit.greatest_density
#print axioms Audit.all_positive_counts
#print axioms Dary.counts_outside_density_domain
#print axioms Dary.CertNormalized.all_corners
#print axioms Dary.CertLow.all_low_corners
#print axioms Dary.CertFiniteOrder.normalized_choices
#print axioms Dary.CertFiniteOrder.normalized_cells
#print axioms Dary.CertFiniteOrder.low_cells
#print axioms Dary.SparseTP.original_tp2_families
#print axioms Dary.CertThird.bounded_third
