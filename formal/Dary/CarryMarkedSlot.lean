import Dary.CarryNoncarryWindows

namespace Dary.Carry

theorem signedMarks_nonneg (xs : List (ℚ×ℚ)) (hx : ∀ a∈xs, 0≤a.1 ∧ 0≤a.2) (j : ℤ) :
    0≤signedMarks xs j := by
  induction xs generalizing j with
  | nil => simp [signedMarks]; split <;> norm_num
  | cons a xs ih =>
    have hn := hx a (by simp)
    have htail := ih (fun z hz => hx z (List.mem_cons_of_mem a hz))
    exact add_nonneg (mul_nonneg hn.1 (htail _)) (mul_nonneg hn.2 (htail _))

/-- A negative degree has zero coefficient, so degree times its
coefficient stays nonnegative on the whole signed indexing domain. -/
theorem signed_degree_nonneg (xs : List (ℚ×ℚ)) (hx : ∀ a∈xs, 0≤a.1 ∧ 0≤a.2) (j : ℤ) :
    0 ≤ (j:ℚ)*signedMarks xs j := by
  by_cases hj : j<0
  · rw [signedMarks_neg xs hj,mul_zero]
  · exact mul_nonneg (by exact_mod_cast le_of_not_gt hj) (signedMarks_nonneg xs hx j)

/-- Euler's count of marked positions bounds the marginal mass of any
one of h+1 exchangeable high slots. No division or positivity assumption
on the product coefficient is required. -/
theorem high_slot_budget (h : ℕ) (z : ℚ×ℚ) (xs : List (ℚ×ℚ))
    (hz : 0≤z.1 ∧ 0≤z.2) (hx : ∀ a∈xs, 0≤a.1 ∧ 0≤a.2) (j : ℤ) :
    ((h:ℚ)+1)*z.2*signedMarks (List.replicate h z ++ xs) (j-1) ≤
      (j:ℚ)*signedMarks (z::(List.replicate h z ++ xs)) j := by
  induction h generalizing j with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,List.replicate_zero,List.nil_append,signedMarks]
    have H := mul_nonneg hz.1 (signed_degree_nonneg xs hx j)
    have J := mul_nonneg hz.2 (signed_degree_nonneg xs hx (j-1))
    push_cast at J
    linarith only [H,J]
  | succ h ih =>
    let ys:=List.replicate h z ++ xs
    have h₀ := mul_le_mul_of_nonneg_left (ih j) hz.1
    have h₁ := mul_le_mul_of_nonneg_left (ih (j-1)) hz.2
    simp only [List.replicate_succ (n:=h),List.cons_append,Nat.cast_succ]
    change ((h:ℚ)+1+1)*z.2*signedMarks (z::ys) (j-1) ≤ (j:ℚ)*signedMarks (z::z::ys) j
    change z.1*(_*z.2*signedMarks ys (j-1)) ≤ z.1*((j:ℚ)*signedMarks (z::ys) j) at h₀
    change z.2*(_*z.2*signedMarks ys (j-1-1)) ≤ z.2*(((j-1:ℤ):ℚ)*signedMarks (z::ys) (j-1)) at h₁
    simp only [signedMarks,Int.cast_sub,Int.cast_one] at h₀ h₁ ⊢
    linarith only [h₀,h₁]

/-- A high slot of some full crossing has marked proportion g V/H.
The individual deletion inequalities for both possible child widths
give the exact one-slot deletion inequality for their mixture. -/
theorem marginal_deletion {p q f g f' g' a b : ℚ}
    (hf : (q+1-p)*f' ≤ (q+1)*f)
    (hg : (q-p)*g' ≤ (q+1)*g) (ha : 0≤a) (hb : 0≤b)
    (hpos : 0<f'*a+g'*b) :
    (q+1-(p+g'*b/(f'*a+g'*b)))*(f'*a+g'*b) ≤ (q+1)*(f*a+g*b) := by
  rw [sub_mul,add_mul p,div_mul_cancel₀ _ hpos.ne']
  linarith only [mul_le_mul_of_nonneg_right hf ha,mul_le_mul_of_nonneg_right hg hb]

end Dary.Carry
