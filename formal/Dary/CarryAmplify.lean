import Dary.CarryLocal

namespace Dary.Carry

/-- Coefficient of the polynomial product of a finite list of slots. -/
def rationalMarks : List (ℚ × ℚ) → ℕ → ℚ
  | [], 0 => 1
  | [], _+1 => 0
  | (f,_)::xs, 0 => f*rationalMarks xs 0
  | (f,g)::xs, j+1 => f*rationalMarks xs (j+1) + g*rationalMarks xs j

theorem rationalMarks_nat (xs : List (ℕ × ℕ)) (j : ℕ) :
    rationalMarks (xs.map fun z => ((z.1:ℚ),(z.2:ℚ))) j = (Profile.marks xs j : ℚ) := by
  induction xs generalizing j with
  | nil => cases j <;> simp [rationalMarks, Profile.marks]
  | cons x xs ih => cases j <;> simp [rationalMarks, Profile.marks, ih]

theorem rationalMarks_replicate (n j : ℕ) (f g : ℚ) :
    rationalMarks (List.replicate n (f,g)) j = crossing n j f g := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [rationalMarks, crossing]
  | succ n ih =>
    rw [List.replicate_succ]
    cases j with
    | zero => simp [rationalMarks, ih, crossing_succ_zero]
    | succ j => simp [rationalMarks, ih, crossing_succ_coeff]

theorem rationalMarks_nonneg (xs : List (ℚ × ℚ))
    (hx : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2) (j : ℕ) : 0 ≤ rationalMarks xs j := by
  induction xs generalizing j with
  | nil => cases j <;> simp [rationalMarks]
  | cons z xs ih =>
    have h := hx z (by simp)
    have tail := ih (fun w hw => hx w (by simp [hw]))
    cases j with
    | zero => exact mul_nonneg h.1 (tail 0)
    | succ j => exact add_nonneg (mul_nonneg h.1 (tail _)) (mul_nonneg h.2 (tail _))

/-- Domination of each sibling by the same two center counts gives one
    factor of two per slot, including if a smaller count is zero. -/
theorem amplify_marks (xs : List (ℚ × ℚ)) {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hroom : ∀ z ∈ xs, 2*z.1 ≤ f ∧ 2*z.2 ≤ g) (j : ℕ) :
    (2:ℚ)^xs.length*rationalMarks xs j ≤ crossing xs.length j f g := by
  induction xs generalizing j with
  | nil => cases j <;> simp [rationalMarks, crossing]
  | cons z xs ih =>
    have tz := fun w (hw : w ∈ xs) => hx w (List.mem_cons_of_mem z hw)
    have tr := fun w (hw : w ∈ xs) => hroom w (List.mem_cons_of_mem z hw)
    have tail := ih tz tr
    have room := hroom z (by simp)
    have hh := hx z (by simp)
    have scale (j : ℕ) := mul_nonneg (pow_nonneg (show (0:ℚ) ≤ 2 by norm_num) xs.length)
      (rationalMarks_nonneg xs tz j)
    have major (a t : ℚ) (ht : 0 ≤ t) (h : 2*a ≤ t) (j : ℕ) :
        (2:ℚ)^xs.length*2*(a*rationalMarks xs j) ≤ t*crossing xs.length j f g := by
      have h' := mul_le_mul h (tail j) (scale j) ht
      linarith only [h']
    cases j with
    | zero =>
      simp only [List.length_cons, rationalMarks, pow_succ, crossing_succ_zero]
      exact major z.1 f hf room.1 0
    | succ j =>
      simp only [List.length_cons, rationalMarks, pow_succ, crossing_succ_coeff]
      linarith only [major z.1 f hf room.1 (j+1), major z.2 g hg room.2 j]

theorem amplified_lower_invariant {d c : ℕ} (hd : 4 ≤ d) (xs : List (ℚ × ℚ))
    (hlen : xs.length = d-2) (f g : ℚ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hroom : ∀ z ∈ xs, 2*z.1 ≤ f ∧ 2*z.2 ≤ g) (v : Degree → ℚ) (hv : ∀ k, 0 ≤ v k)
    (w : ℚ) (hw : 0 ≤ w) (hlower : w ≤ weightedQuad (rationalMarks xs) c v) :
    4*w ≤ projectQuad (d-2) c f g (v .zero) (v .one) (v .two) := by
  have hweight := weightedQuad_weights_mono (amplify_marks xs hf hg hx hroom) c v hv
  rw [weightedQuad_scale, weightedQuad_project, hlen] at hweight
  have hpow : (4:ℚ) ≤ 2^(d-2) := by
    have h := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 2 ≤ d-2 by omega)
    norm_num at h ⊢
    exact h
  have hl := mul_le_mul_of_nonneg_left hlower (pow_nonneg (show (0:ℚ) ≤ 2 by norm_num) (d-2))
  exact le_trans (mul_le_mul_of_nonneg_right hpow hw) (le_trans hl hweight)

end Dary.Carry
