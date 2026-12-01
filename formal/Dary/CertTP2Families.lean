import Dary.CertTP2Reduction
import Dary.SparseTP

namespace Dary.SparseTP
open Dary Profile

/-- The exact two finite families of the original adjacent-width checker.
The small branch is covered by the finite proof tree emitted in SparseTP. -/
theorem original_tp2_families {d j n : Nat} (hd : 3 ≤ d) (hj : 2 ≤ j)
    (family : (d ≤ 17 ∧ j ≤ 7 ∧ j < d) ∨ (d ≤ 10 ∧ d ≤ j ∧ j ≤ 20))
    (hl : max (j+1) (d*(j-1)) ≤ n) (_hu : n < 2*j*j)
    (priorj : ColumnExtremality d (by omega) (evenTree d j (by omega) (by omega)))
    (priorg : ColumnExtremality d (by omega) (evenTree d (j+1) (by omega) (by omega))) :
    predicate d j n :=
  original_tp2_families_of_residual (fun {_ _ _} => residual) hd hj family hl _hu priorj priorg

end Dary.SparseTP
