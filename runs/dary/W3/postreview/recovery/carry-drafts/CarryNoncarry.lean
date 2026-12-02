import Dary.CarryAlgebra

namespace Dary.Carry

/-- On a noncarry the three within values are L−B,L,L+B.
    The crossing determinant and a one-step growth comparison suffice
    even when all crossing values vanish. -/
theorem noncarry_mixed_correction {L B C Cm Cp : ℚ}
    (hL : B ≤ L) (hB : 0 ≤ B) (hCm : 0 ≤ Cm) (hC : Cm ≤ C) (hCp : C ≤ Cp)
    (hdet : Cm*Cp ≤ C^2) (hchange : (L-B)*Cp ≤ (L+B)*C) :
    0 ≤ L*(2*C-Cm-Cp)+B*(Cp-Cm) := by
  have hcpn : 0 ≤ Cp := le_trans (le_trans hCm hC) hCp
  by_cases hz : Cp = 0
  · have signs : C=0 ∧ Cm=0 := by constructor <;> linarith
    rw [hz,signs.1,signs.2]
    simp
  have pp := lt_of_le_of_ne hcpn (Ne.symm hz)
  have h₁ := mul_le_mul_of_nonneg_left hdet (show 0 ≤ L+B by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hCp) (sub_nonneg.mpr hchange)
  apply le_of_mul_le_mul_left _ pp
  nlinarith only [h₁,h₂]

theorem noncarry_cross_growth {L B C Cp q E : ℚ} (hq : 0 < q+1)
    (hL : 0 ≤ L+B) (hCp : 0 ≤ Cp)
    (hdelete : (q+1-E)*Cp ≤ (q+1)*C) (hsize : E*L ≤ (2*(q+1)-E)*B) :
    (L-B)*Cp ≤ (L+B)*C := by
  have h₁ := mul_le_mul_of_nonneg_left hdelete hL
  have h₂ := mul_le_mul_of_nonneg_right hsize hCp
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₁,h₂]

theorem noncarry_clone_budget {d q r u E A B : ℚ} (hd : 0 ≤ d) (hu : 0 < u)
    (hB : 0 ≤ B) (he : 0 ≤ E) (hclone : u*A ≤ q*B)
    (hwidth : E*(d*q+(r+1)*u) ≤ 2*u*(q+1)) :
    E*(d*A+r*B) ≤ (2*(q+1)-E)*B := by
  have h₁ := mul_le_mul_of_nonneg_right hwidth hB
  have h₂ := mul_le_mul_of_nonneg_left hclone (mul_nonneg hd he)
  apply le_of_mul_le_mul_left _ hu
  linarith only [h₁,h₂]

theorem noncarry_edge_budget {q r u E B : ℚ} (hq : q+1=u) (hB : 0 ≤ B)
    (hr : (r+1)*E ≤ 2*u) : E*(r*B) ≤ (2*(q+1)-E)*B := by
  have h := mul_le_mul_of_nonneg_right hr hB
  rw [hq]
  linarith only [h]

/-- The nuisance term in the high-capacity slot tilt is paid for by the
    width room. This is the noncarry geometric estimate at every residue. -/
theorem noncarry_width_budget {d r u v E q θ : ℚ} (hd : 0 < d) (hr : 0 ≤ r)
    (hlow : r+1 ≤ d) (hu : 1 ≤ u) (hq : u ≤ q) (hv : v ≤ u+1)
    (hθ : 0 ≤ θ) (hE : d*E ≤ v+(d-r-1)*θ)
    (hprice : d*θ*(q+u) ≤ v*u) :
    E*(d*q+(r+1)*u) ≤ 2*u*(q+1) := by
  let h := d-r-1
  have hn : 0 ≤ h := by dsimp [h]; linarith
  have den : 0 ≤ d*q+(r+1)*u := add_nonneg (mul_nonneg hd.le (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  have w₁ := mul_le_mul_of_nonneg_right hE den
  have w₂ := mul_le_mul_of_nonneg_left hprice hn
  have w₃ : 0 ≤ h^2*θ*u := mul_nonneg (mul_nonneg (sq_nonneg _) hθ) (by linarith)
  have w₄ := mul_le_mul_of_nonneg_right hv (show 0 ≤ q+u by linarith)
  have w₅ := mul_nonneg (show 0 ≤ u-1 by linarith) (sub_nonneg.mpr hq)
  have w₆ : v*(q+u) ≤ 2*u*(q+1) := by nlinarith only [w₄,w₅]
  have w₇ := mul_le_mul_of_nonneg_left w₆ hd.le
  apply le_of_mul_le_mul_left _ hd
  dsimp [h] at w₂ w₃
  nlinarith only [w₁,w₂,w₃,w₇]

theorem noncarry_ratio_price {d p q u ρ : ℚ} (hd : 4 ≤ d) (hp : 1 ≤ p)
    (hu : d*p ≤ u) (hq : u ≤ q) (hρ : 1 ≤ ρ)
    (hbound : (ρ-1)*(q^2-p^2) ≤ q+p^2) :
    (ρ-1)*(q+u) ≤ d*p^2 := by
  have dp : 0 < d := by linarith
  have pp : 0 < p := by linarith
  have q4 : 4*p ≤ q := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) pp.le,hu,hq]
  have qp : 0 < q := by linarith
  have hsq : 3*p^2 ≤ q^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr q4) (show 0 ≤ q+4*p by linarith),sq_nonneg p]
  have h₁ := mul_le_mul_of_nonneg_left (show q+u ≤ 2*q by linarith) (sub_nonneg.mpr hρ)
  have h₂ : 2*q^2 ≤ 3*(q^2-p^2) := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ)
  have h₄ := mul_le_mul_of_nonneg_right h₁ qp.le
  have h₅ : ((ρ-1)*(q+u))*q ≤ 3*(q+p^2) := by nlinarith only [h₄,h₃,hbound]
  have p₀ : d*p ≤ q := le_trans hu hq
  have p₁ : d*p^2 ≤ q*p := by nlinarith only [mul_le_mul_of_nonneg_right p₀ pp.le]
  have hdp : 4 ≤ d*p := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr hp),hd]
  have hdf : 3*d+3*p ≤ 4*d*p := by
    nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr hp),mul_nonneg (show 0 ≤ d-3 by linarith) pp.le]
  have ds : 3*d+3*p ≤ (d*p)^2 := by
    nlinarith only [hdf,mul_nonneg (sub_nonneg.mpr hdp) (mul_nonneg dp.le pp.le)]
  have b₁ := mul_le_mul_of_nonneg_right ds qp.le
  have b₂ := mul_le_mul_of_nonneg_left h₅ dp.le
  apply le_of_mul_le_mul_left _ dp
  apply le_of_mul_le_mul_left _ qp
  nlinarith only [b₁,b₂,p₁]

end Dary.Carry