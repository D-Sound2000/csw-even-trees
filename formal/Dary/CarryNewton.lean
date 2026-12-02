import Dary.CarryAmplify

namespace Dary.Carry

/-- The coefficient of a finite product of linear slot rows, with zero extension
    outside the natural degrees. -/
def signedMarks : List (ℚ×ℚ) → ℤ → ℚ
  | [], j => if j=0 then 1 else 0
  | s::xs, j => s.1*signedMarks xs j + s.2*signedMarks xs (j-1)

def coefLC (c : ℤ → ℚ) : Prop := ∀ i j, i≤j → c (i-1)*c (j+1) ≤ c i*c j

theorem signedMarks_neg (xs : List (ℚ×ℚ)) {j : ℤ} (hj : j<0) : signedMarks xs j=0 := by
  induction xs generalizing j with
  | nil => simp [signedMarks,ne_of_lt hj]
  | cons s xs ih => simp [signedMarks,ih hj,ih (show j-1<0 by omega)]

theorem signedMarks_nat (xs : List (ℚ×ℚ)) (j : ℕ) :
    signedMarks xs j = rationalMarks xs j := by
  induction xs generalizing j with
  | nil => cases j <;> simp [signedMarks,rationalMarks] <;> omega
  | cons s xs ih =>
    cases j with
    | zero =>
      have h : signedMarks xs 0 = rationalMarks xs 0 := ih 0
      simp [signedMarks,rationalMarks,h,signedMarks_neg xs (show (-1:ℤ)<0 by decide)]
    | succ j =>
      simp only [signedMarks,rationalMarks,Nat.cast_succ,add_sub_cancel_right]
      rw [←Nat.cast_succ,ih,ih]

theorem extend_coefLC {c : ℤ→ℚ} (hc : coefLC c) {a b : ℚ} (ha : 0≤a) (hb : 0≤b) :
    coefLC (fun j => a*c j+b*c (j-1)) := by
  intro i j hij
  have d₀ := hc i j hij
  have d₂ := hc (i-1) (j-1) (by omega)
  have d₁b := hc (i-1) j (by omega)
  have mid : c (i-1)*c j ≤ c i*c (j-1) := by
    by_cases h : i=j
    · subst j; rw [mul_comm]
    · have h := hc i (j-1) (by omega)
      simpa using h
  have d₁ := le_trans d₁b mid
  have l₀ := mul_le_mul_of_nonneg_left d₀ (sq_nonneg a)
  have l₁ := mul_le_mul_of_nonneg_left d₁ (mul_nonneg ha hb)
  have l₂ := mul_le_mul_of_nonneg_left d₂ (sq_nonneg b)
  simp only [add_sub_cancel_right,sub_add_cancel] at *
  linarith only [l₀,l₁,l₂]

theorem signedMarks_lc (xs : List (ℚ×ℚ)) (hx : ∀ s∈xs,0≤s.1 ∧ 0≤s.2) :
    coefLC (signedMarks xs) := by
  induction xs with
  | nil =>
    intro i j hij
    by_cases a : i-1=0
    · have b : j+1≠0 := by omega
      simp [signedMarks,a,b]
      repeat' split <;> norm_num
    · simp [signedMarks,a]
      repeat' split <;> norm_num
  | cons s xs ih =>
    exact extend_coefLC (ih fun t ht => hx t (List.mem_cons_of_mem s ht))
      (hx s (by simp)).1 (hx s (by simp)).2

def bilinear (c : ℤ→ℚ) (b : ℤ) (x y : ℚ×ℚ) :=
  c b*x.1*y.1 + c (b-1)*(x.1*y.2+x.2*y.1)+c (b-2)*x.2*y.2

def noncarryCross (c : ℤ→ℚ) (b : ℤ) (x y : ℚ×ℚ) : Window :=
  ⟨bilinear c b x x,bilinear c b x y,bilinear c b y y⟩

theorem noncarry_cross_det (xs : List (ℚ×ℚ)) (hx : ∀ s∈xs,0≤s.1 ∧ 0≤s.2)
    (b : ℤ) (x y : ℚ×ℚ) (k : Degree) :
    0 ≤ detCoeff k (fun i => noncarryCross (signedMarks xs) (if i then b+1 else b) x y) := by
  let c := signedMarks xs
  have lc : coefLC c := signedMarks_lc xs hx
  have h₀ := lc (b-1) (b-1) (by omega)
  have h₁ := lc (b-1) b (by omega)
  have h₂ := lc b b (by omega)
  have D := sq_nonneg (x.1*y.2-x.2*y.1)
  cases k with
  | zero =>
    have h := mul_nonneg (sub_nonneg.mpr h₀) D
    change 0 ≤ detCoeff .zero (fun i => noncarryCross c (if i then b+1 else b) x y)
    simp only [detCoeff,conv,pairs,noncarryCross,bilinear,Bool.false_eq_true,if_false]
    rw [show b-2=b-1-1 by omega]
    simp only [sub_add_cancel] at h
    nlinarith only [h]
  | one =>
    have h := mul_nonneg (sub_nonneg.mpr h₁) D
    change 0 ≤ detCoeff .one (fun i => noncarryCross c (if i then b+1 else b) x y)
    simp only [detCoeff,conv,pairs,noncarryCross,bilinear,Bool.false_eq_true,if_false,if_true,add_sub_cancel_right]
    rw [show b+1-2=b-1 by omega,show b-2=b-1-1 by omega]
    nlinarith only [h]
  | two =>
    have h := mul_nonneg (sub_nonneg.mpr h₂) D
    change 0 ≤ detCoeff .two (fun i => noncarryCross c (if i then b+1 else b) x y)
    simp only [detCoeff,conv,pairs,noncarryCross,bilinear,if_true,add_sub_cancel_right]
    rw [show b+1-2=b-1 by omega]
    nlinarith only [h]

end Dary.Carry