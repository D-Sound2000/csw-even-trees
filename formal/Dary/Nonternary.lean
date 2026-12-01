import Dary.CarryTailCoverage
import Dary.CertLowCoverage
import Dary.LeafThirdComplete

namespace Dary

/-- Counts of actual leaf subsets in every bounded-degree host at every arity
at least four. The ternary induction is independent of this conclusion. -/
theorem nonternary_extremality {d : Nat} (hd : 4≤d) :
    Root.HostExtremality d (by omega) := by
  intro host valid k hk
  have col := Root.Coverage.nonternary_at Root.Coverage.tail_verified
    Root.Coverage.other_low_verified hd (fun b s x => Root.Triple.bounded_verified d b s x hd) hk
  simpa only [sourceColumn_positive _ _ _ _ (Root.positive_leaves valid)] using col host valid

end Dary
