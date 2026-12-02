import Dary.CarryAlgebra

namespace Dary.Carry

/-- The h equivalent high-capacity slots collectively use at most c large
    marks. Together with E ≤ p+1, this alone pays the noncarry correction
    at every nonstar width and residue. -/
theorem noncarry_mark_geometry {d h p c E u q : ℚ}
    (hp : 1 ≤ p) (hh : 2 ≤ h) (hhd : h ≤ d)
    (hbase : p ≤ E) (hmax : E ≤ p+1) (hmarks : h*(E-p) ≤ c)
    (hwidth : d*p+c ≤ u+1) (hu : 0 ≤ u) (hq : u ≤ q) :
    E*(d*q+h*u) ≤ 2*u*(q+1) := by
  have h₁ := mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hhd)
  have h₂ := mul_nonneg (sub_nonneg.mpr hhd) (sub_nonneg.mpr hp)
  have middle : (d+h)*E ≤ 2*(u+1) := by
    linarith only [h₁,h₂,hmarks,hwidth]
  have h₃ := mul_nonneg (show 0 ≤ E-1 by linarith) (show 0 ≤ h by linarith)
  have slope : d*E ≤ 2*u := by nlinarith only [middle,h₃,hh]
  have room := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr slope)
  have center := mul_le_mul_of_nonneg_left middle hu
  nlinarith only [room,center]

theorem noncarry_mark_boundary {d h p c E u : ℚ}
    (hp : 0 ≤ p) (hhd : h ≤ d) (hmarks : h*(E-p) ≤ c)
    (hwidth : d*p+c ≤ u+1) (hu : 1 ≤ u) :
    h*E ≤ 2*u := by
  have bound := mul_le_mul_of_nonneg_right hhd hp
  linarith only [bound,hmarks,hwidth,hu]

end Dary.Carry