import Dary.CarryCurvature

namespace Dary.Carry

/-- The coefficient of degree c of (f+zg)^n times the quadratic with
    coefficients k₀,k₁,k₂. The missing lower degrees are genuinely zero. -/
def projectQuad (n c : ℕ) (f g k₀ k₁ k₂ : ℚ) : ℚ :=
  match c with
  | 0 => crossing n 0 f g*k₀
  | 1 => crossing n 1 f g*k₀ + crossing n 0 f g*k₁
  | j+2 => crossing n (j+2) f g*k₀ + crossing n (j+1) f g*k₁ + crossing n j f g*k₂

theorem projectQuad_nonneg (n c : ℕ) {f g k₀ k₁ k₂ : ℚ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h₀ : 0 ≤ k₀) (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) :
    0 ≤ projectQuad n c f g k₀ k₁ k₂ := by
  cases c with
  | zero => exact mul_nonneg (crossing_nonneg hf hg) h₀
  | succ j =>
    cases j with
    | zero =>
      exact add_nonneg (mul_nonneg (crossing_nonneg hf hg) h₀)
        (mul_nonneg (crossing_nonneg hf hg) h₁)
    | succ j =>
      exact add_nonneg (add_nonneg (mul_nonneg (crossing_nonneg hf hg) h₀)
        (mul_nonneg (crossing_nonneg hf hg) h₁)) (mul_nonneg (crossing_nonneg hf hg) h₂)

private theorem binom_low (n c : ℕ) :
    ((n+1).choose c:ℚ)*(↑(n+1-c):ℚ) = (n+1:ℚ)*(n.choose c:ℚ) := by
  have h := (Nat.choose_mul_succ_eq n c).symm
  rw [Nat.mul_comm (n.choose c)] at h
  exact_mod_cast h

private theorem binom_high (n c : ℕ) :
    ((n+1).choose (c+1):ℚ)*(c+1:ℚ) = (n+1:ℚ)*(n.choose c:ℚ) := by
  exact_mod_cast (Nat.succ_mul_choose_eq n c).symm

private theorem secondPower_nat (a : ℕ) (x : ℚ) :
    secondPower a x = (a:ℚ)*(↑(a-1):ℚ)*x^(a-2) := by
  cases a with
  | zero => simp [secondPower]
  | succ a => simp [secondPower]

theorem profile_loLo (n c : ℕ) (f g : ℚ) :
    (profile (n+2) c).loLo f g = (n+2:ℚ)*(n+1)*crossing n c f g := by
  unfold profile Slots.loLo crossing
  rw [secondPower_nat, show n+2-c-1=n+1-c by omega, show n+2-c-2=n-c by omega]
  have a := binom_low (n+1) c
  have b := binom_low n c
  have h (z : ℚ) : ((n+2).choose c:ℚ)*(↑(n+2-c):ℚ)*(↑(n+1-c):ℚ)*z =
       (n+2:ℚ)*(n+1)*(n.choose c:ℚ)*z := by
    rw [a]
    rw [mul_assoc (↑(n+1)+1:ℚ) (↑((n+1).choose c)) _, b, Nat.cast_add_one]
    ring1
  linarith only [h (f^(n-c)*g^c)]

theorem profile_loHi_zero (n : ℕ) (f g : ℚ) :
    (profile (n+2) 0).loHi f g = 0 := by simp [profile, Slots.loHi, firstPower]

theorem profile_loHi_succ (n j : ℕ) (f g : ℚ) :
    (profile (n+2) (j+1)).loHi f g = (n+2:ℚ)*(n+1)*crossing n j f g := by
  unfold profile Slots.loHi firstPower crossing
  have a := binom_high (n+1) j
  have b := binom_low n j
  have h (z : ℚ) : ((n+2).choose (j+1):ℚ)*(j+1)*(↑(n+1-j):ℚ)*z =
       (n+2:ℚ)*(n+1)*(n.choose j:ℚ)*z := by
    rw [a, mul_assoc (↑(n+1)+1:ℚ) (↑((n+1).choose j)) _, b, Nat.cast_add_one]
    ring1
  simp only [Nat.succ_sub_succ_eq_sub, Nat.add_one_sub_one, Nat.sub_zero, Nat.cast_add_one]
  rw [show n+1-j-1=n-j by omega]
  linarith only [h (f^(n-j)*g^j)]

theorem profile_hiHi_zero (n : ℕ) (f g : ℚ) :
    (profile (n+2) 0).hiHi f g = 0 := by simp [profile, Slots.hiHi, secondPower]

theorem profile_hiHi_one (n : ℕ) (f g : ℚ) :
    (profile (n+2) 1).hiHi f g = 0 := by simp [profile, Slots.hiHi, secondPower]

theorem profile_hiHi_succ_succ (n j : ℕ) (f g : ℚ) :
    (profile (n+2) (j+2)).hiHi f g = (n+2:ℚ)*(n+1)*crossing n j f g := by
  unfold profile Slots.hiHi crossing
  rw [secondPower_nat, show j+2-1=j+1 by omega, show j+2-2=j by omega,
    show n+2-(j+2)=n-j by omega]
  have a := binom_high (n+1) (j+1)
  have b := binom_high n j
  have h (z : ℚ) : ((n+2).choose (j+2):ℚ)*(↑(j+2):ℚ)*(↑(j+1):ℚ)*z =
       (n+2:ℚ)*(n+1)*(n.choose j:ℚ)*z := by
    rw [Nat.cast_add_one (j+1), Nat.cast_add_one j, Nat.cast_add_one] at *
    rw [a, mul_assoc (↑n+1+1:ℚ) (↑((n+1).choose (j+1))) _, b]
    ring1
  linarith only [h (f^(n-j)*g^j)]

/-- Unnormalized without-replacement Hessian is d(d−1) times the required
    literal coefficient projection. -/
theorem profile_hessian (n c : ℕ) (f g k₀ k₁ k₂ : ℚ) :
    (profile (n+2) c).hessian f g k₀ k₁ k₂ =
      (n+2:ℚ)*(n+1)*projectQuad n c f g k₀ k₁ k₂ := by
  unfold Slots.hessian
  rw [profile_loLo]
  cases c with
  | zero => rw [profile_loHi_zero, profile_hiHi_zero]; unfold projectQuad; ring1
  | succ j =>
    cases j with
    | zero => rw [profile_loHi_succ, profile_hiHi_one]; unfold projectQuad; ring1
    | succ j =>
      rw [profile_loHi_succ, profile_hiHi_succ_succ]
      unfold projectQuad
      ring1

/-- The all-arity crossing-only determinant comparison, coefficient by
    coefficient. This includes all support boundaries. -/
theorem crossing_curvature {d : ℕ} (hd : 2 ≤ d) (k : Degree) (m : Bool → ℕ)
    (hm : ∀ i, m i ≤ d) (hnear : ∀ i j, m i ≤ m j+1) (f g : Window)
    (hf : 0 ≤ f.now) (hg : 0 ≤ g.now) (k₀ : 0 ≤ f.det)
    (k₁ : 0 ≤ polarDet f g) (k₂ : 0 ≤ g.det) :
    ((d:ℚ)-1)*conv k (fun i => crossing d (m i) f.now g.now)
      (fun i => projectQuad (d-2) (m i) f.now g.now f.det (polarDet f g) g.det) ≤
      (d:ℚ) * detCoeff k (fun i => profWindow d (m i) f g) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 n] at *
  have h := profile_slot_bound (show 0 < n+2 by omega) k m hm hnear f g hf hg k₀ k₁ k₂
  simp only [profile_hessian, Nat.cast_add, Nat.cast_ofNat] at h
  have nd : (0:ℚ) < n+2 := by exact_mod_cast (show 0 < n+2 by omega)
  apply le_of_mul_le_mul_left _ nd
  cases k <;> simp only [conv,pairs,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat] at * <;>
    linarith only [h]

end Dary.Carry
