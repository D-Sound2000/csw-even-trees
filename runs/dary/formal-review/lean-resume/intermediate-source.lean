import Dary.CarryTailCoverage
import Dary.CertLowCoverage
import Dary.CertThirdDegree4Part001
import Dary.CertThirdDegree5Part001
import Dary.CertThirdDegree6Part001
import Dary.CertThirdDegree7Part001
import Dary.CertThirdDegree8Part001
import Dary.CertThirdDegree9Part001
import Dary.CertThirdDegree10Part001
import Dary.CertThirdDegree11Part001

open Dary
theorem Audit.intermediate {d : Nat} (hd : 4≤d) (du : d≤11) : Root.HostExtremality d (by omega) := by
  have grade : CertThird.degree d := by
    rcases (show d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 by omega) with h|h|h|h|h|h|h|h <;> subst d <;> first | exact CertThird.degree_4 | exact CertThird.degree_5 | exact CertThird.degree_6 | exact CertThird.degree_7 | exact CertThird.degree_8 | exact CertThird.degree_9 | exact CertThird.degree_10 | exact CertThird.degree_11
  have bound : Root.Triple.BoundedThirdAt d hd := by
    intro b s x _ bl bh sl sh dx xl xh mid len lower
    exact CertThird.numerical (by omega) bl bh mid len lower (grade s sl (by omega) x (by omega) (by omega))
  intro host valid k hk
  have col := Root.Coverage.nonternary_at Root.Coverage.tail_verified Root.Coverage.other_low_verified hd bound hk
  simpa only [sourceColumn_positive _ _ _ _ (Root.positive_leaves valid)] using col host valid
#print axioms Audit.intermediate
