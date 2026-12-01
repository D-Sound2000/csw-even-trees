import Dary
import Dary.CertFinite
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

#print axioms Audit.original_conjecture
#print axioms Dary.CertFiniteOrder.normalized_choices
#print axioms Dary.CertFiniteOrder.normalized_cells
#print axioms Dary.CertFiniteOrder.low_cells
#print axioms Dary.SparseTP.original_tp2_families
#print axioms Dary.CertThird.bounded_third
