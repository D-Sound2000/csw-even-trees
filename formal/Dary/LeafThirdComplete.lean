import Dary.LeafThirdBlock
import Dary.CertThirdAll

namespace Dary.Root.Triple

/-- The numerical kernel certificate discharges the sole bounded premise of
third-block extremality. Each profile entry counts actual induced subsets. -/
theorem bounded_verified : BoundedThird := by
  intro d b s x dl dh bl bh sl sh dx xl xh mid len lower
  exact Dary.CertThird.bounded_third dl dh bl bh sl sh dx xl xh mid len lower

theorem finite_third_extremality {d k : Nat} (hd : 4≤d) (hk : 0<k) (hkd : k≤3*d) :
    ColumnExtremality d (by omega) (evenTree d k (by omega) hk) :=
  finite_third_of_bounded bounded_verified hd hk hkd

end Dary.Root.Triple
