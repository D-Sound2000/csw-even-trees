import Dary.CarryProjection

namespace Dary.Carry

/-- A quadratic is represented by its three coefficients. -/
def weightedQuad (weight : ℕ → ℚ) (c : ℕ) (v : Degree → ℚ) : ℚ :=
  match c with
  | 0 => weight 0*v .zero
  | 1 => weight 1*v .zero + weight 0*v .one
  | j+2 => weight (j+2)*v .zero + weight (j+1)*v .one + weight j*v .two

theorem weightedQuad_mono (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) (c : ℕ)
    {a b : Degree → ℚ} (h : ∀ k, a k ≤ b k) : weightedQuad w c a ≤ weightedQuad w c b := by
  have hmul (j : ℕ) (k : Degree) := mul_le_mul_of_nonneg_left (h k) (hw j)
  cases c with
  | zero => exact hmul 0 .zero
  | succ j =>
    cases j with
    | zero => exact add_le_add (hmul 1 .zero) (hmul 0 .one)
    | succ j => exact add_le_add (add_le_add (hmul _ .zero) (hmul _ .one)) (hmul _ .two)

theorem weightedQuad_weights_mono {v w : ℕ → ℚ} (h : ∀ j, v j ≤ w j) (c : ℕ)
    (a : Degree → ℚ) (ha : ∀ k, 0 ≤ a k) : weightedQuad v c a ≤ weightedQuad w c a := by
  have hm (j : ℕ) (k : Degree) := mul_le_mul_of_nonneg_right (h j) (ha k)
  cases c with
  | zero => exact hm 0 .zero
  | succ j =>
    cases j with
    | zero => exact add_le_add (hm 1 .zero) (hm 0 .one)
    | succ j => exact add_le_add (add_le_add (hm _ .zero) (hm _ .one)) (hm _ .two)

theorem weightedQuad_add (w : ℕ → ℚ) (c : ℕ) (a b : Degree → ℚ) :
    weightedQuad w c (fun k => a k+b k) = weightedQuad w c a + weightedQuad w c b := by
  rcases c with _ | (_ | j) <;> unfold weightedQuad <;> ring1

theorem weightedQuad_scale (s : ℚ) (w : ℕ → ℚ) (c : ℕ) (a : Degree → ℚ) :
    weightedQuad (fun j => s*w j) c a = s*weightedQuad w c a := by
  rcases c with _ | (_ | j) <;> unfold weightedQuad <;> ring1

theorem weightedQuad_project (n c : ℕ) (f g : ℚ) (v : Degree → ℚ) :
    weightedQuad (fun j => crossing n j f g) c v = projectQuad n c f g (v .zero) (v .one) (v .two) := by
  rcases c with _ | (_ | j) <;> rfl

theorem crossing_curvature_three {d : ℕ} (hd : 4 ≤ d) (k : Degree) (m : Bool → ℕ)
    (hm : ∀ i, m i ≤ d) (hnear : ∀ i j, m i ≤ m j+1) (f g : Window)
    (hf : 0 ≤ f.now) (hg : 0 ≤ g.now) (k₀ : 0 ≤ f.det) (k₁ : 0 ≤ polarDet f g)
    (k₂ : 0 ≤ g.det) (w : Bool → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hlocal : ∀ i, 4*w i ≤ projectQuad (d-2) (m i) f.now g.now f.det (polarDet f g) g.det) :
    3*conv k (fun i => crossing d (m i) f.now g.now) w ≤
      detCoeff k (fun i => profWindow d (m i) f g) := by
  have hz (i : Bool) : 0 ≤ crossing d (m i) f.now g.now := crossing_nonneg hf hg
  have hcurv := crossing_curvature (by omega : 2 ≤ d) k m hm hnear f g hf hg k₀ k₁ k₂
  have h := pairs_mono k (fun i j => mul_le_mul_of_nonneg_left (hlocal j) (hz i))
  have h₀ : 0 ≤ conv k (fun i => crossing d (m i) f.now g.now) w :=
    pairs_nonneg k (fun i j => mul_nonneg (hz i) (hw j))
  have h₁ : 4 * conv k (fun i => crossing d (m i) f.now g.now) w ≤
      conv k (fun i => crossing d (m i) f.now g.now) (fun i =>
        projectQuad (d-2) (m i) f.now g.now f.det (polarDet f g) g.det) := by
    cases k <;> simp only [conv,pairs] at * <;> linarith only [h]
  have hdq : (4:ℚ) ≤ d := by exact_mod_cast hd
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (d:ℚ)-1 by linarith)
  have h₃ := mul_nonneg (show 0 ≤ (d:ℚ)-4 by linarith) h₀
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < d by linarith)
  linarith only [hcurv,h₂,h₃]

theorem oneSlot_zero_coeff (n : ℕ) (f g x y : ℚ) :
    oneSlot n 0 f g x y = x*crossing n 0 f g := by simp [oneSlot,crossing]

theorem oneSlot_succ_coeff (n j : ℕ) (f g x y : ℚ) :
    oneSlot n (j+1) f g x y = x*crossing n (j+1) f g + y*crossing n j f g := rfl

theorem crossing_succ_zero (n : ℕ) (f g : ℚ) :
    crossing (n+1) 0 f g = f*crossing n 0 f g := by rw [crossing_eq_oneSlot, oneSlot_zero_coeff]

theorem crossing_succ_coeff (n j : ℕ) (f g : ℚ) :
    crossing (n+1) (j+1) f g = f*crossing n (j+1) f g + g*crossing n j f g := by
  rw [crossing_eq_oneSlot, oneSlot_succ_coeff]

theorem projected_linear_product (n c : ℕ) (x w : Bool → ℚ) :
    weightedQuad (fun j => crossing n j (x false) (x true)) c (fun k => conv k x w) =
      oneSlot (n+1) c (x false) (x true) (w false) (w true) := by
  rcases c with _ | (_ | j) <;>
    simp only [weightedQuad,oneSlot_zero_coeff,oneSlot_succ_coeff,
      crossing_succ_coeff,crossing_succ_zero,conv,pairs] <;> ring1

/-- Once the carry determinant estimate is known, multiply it by A^(d−2)
    and use the previous host inequality at q. The second summand on the
    left is precisely the coefficient of A^(d−1) W_A. -/
theorem carry_host_propagation (n c : ℕ) (a y : Bool → Window) (old : ℚ)
    (ha : ∀ i, 0 ≤ (a i).now) (hw : ∀ i, 0 ≤ (a i).second)
    (hdet : ∀ k, conv k (fun i => (a i).back) (fun i => (a i).fwd) +
      conv k (fun i => (a i).now) (fun i => (a i).second) ≤ detCoeff k y)
    (hprev : old ≤ weightedQuad (fun j => crossing n j (a false).now (a true).now)
      c (fun k => detCoeff k a)) :
    old + oneSlot (n+1) c (a false).now (a true).now (a false).second (a true).second ≤
      weightedQuad (fun j => crossing n j (a false).now (a true).now) c (fun k => detCoeff k y) := by
  let γ := fun j => crossing n j (a false).now (a true).now
  have hγ (j : ℕ) : 0 ≤ γ j := crossing_nonneg (ha false) (ha true)
  let b := fun k => conv k (fun i => (a i).back) (fun i => (a i).fwd)
  let w := fun k => conv k (fun i => (a i).now) (fun i => (a i).second)
  have wpos (k : Degree) : 0 ≤ w k := pairs_nonneg k (fun i j => mul_nonneg (ha i) (hw j))
  have db (k : Degree) : detCoeff k a ≤ b k := by
    rw [detCoeff_centered]
    exact sub_le_self _ (wpos k)
  have p := le_trans hprev (weightedQuad_mono γ hγ c db)
  have h := weightedQuad_mono γ hγ c hdet
  change weightedQuad γ c (fun k => b k+w k) ≤ _ at h
  rw [weightedQuad_add] at h
  have e := projected_linear_product n c (fun i => (a i).now) (fun i => (a i).second)
  change weightedQuad γ c w = _ at e
  linarith only [e,h,p]

end Dary.Carry
