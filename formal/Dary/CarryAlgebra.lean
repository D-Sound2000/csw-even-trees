import Dary.CarryTilt

namespace Dary.Carry

/-- Three coefficients of a product of two linear polynomials. -/
inductive Degree | zero | one | two deriving DecidableEq

/-- Sum over the ordered pairs of bits that contribute to one coefficient. -/
def pairs (k : Degree) (term : Bool → Bool → ℚ) : ℚ :=
  match k with
  | .zero => term false false
  | .one => term false true + term true false
  | .two => term true true

def conv (k : Degree) (x y : Bool → ℚ) : ℚ := pairs k fun i j => x i * y j

theorem pairs_nonneg (k : Degree) {t : Bool → Bool → ℚ}
    (ht : ∀ i j, 0 ≤ t i j) : 0 ≤ pairs k t := by
  cases k with
  | zero => exact ht _ _
  | one => exact add_nonneg (ht _ _) (ht _ _)
  | two => exact ht _ _

theorem pairs_mono (k : Degree) {a b : Bool → Bool → ℚ}
    (h : ∀ i j, a i j ≤ b i j) : pairs k a ≤ pairs k b := by
  cases k with
  | zero => exact h _ _
  | one => exact add_le_add (h _ _) (h _ _)
  | two => exact h _ _

def detCoeff (k : Degree) (w : Bool → Window) : ℚ :=
  conv k (fun i => (w i).now) (fun i => (w i).now) -
  conv k (fun i => (w i).prev) (fun i => (w i).next)

/-- The center at a carry has d equal within counts. In either direction
    exactly one slot changes, for both the within and the crossing terms. -/
def carryWindow (d : ℚ) (a c : Window) : Window where
  prev := d*a.now+c.now - (a.back+c.back)
  now := d*a.now+c.now
  next := d*a.now+c.now + (a.fwd+c.fwd)

def profWindow (d c : ℕ) (f g : Window) : Window where
  prev := crossing d c f.now g.now - crossingIncrement d c f.now g.now f.back g.back
  now := crossing d c f.now g.now
  next := crossing d c f.now g.now + crossingIncrement d c f.now g.now f.fwd g.fwd

@[simp] theorem profWindow_back (d c : ℕ) (f g : Window) :
    (profWindow d c f g).back = crossingIncrement d c f.now g.now f.back g.back := by
  unfold profWindow Window.back
  simp

@[simp] theorem profWindow_fwd (d c : ℕ) (f g : Window) :
    (profWindow d c f g).fwd = crossingIncrement d c f.now g.now f.fwd g.fwd := by
  unfold profWindow Window.fwd
  simp

theorem detCoeff_centered (k : Degree) (w : Bool → Window) :
    detCoeff k w = conv k (fun i => (w i).back) (fun i => (w i).fwd) -
      conv k (fun i => (w i).now) (fun i => (w i).second) := by
  cases k <;> simp only [detCoeff, conv, pairs, Window.second, Window.back, Window.fwd] <;> ring1

theorem centered_carry_expansion (k : Degree) (d : ℚ) (a c : Bool → Window) :
    detCoeff k (fun i => carryWindow d (a i) (c i)) =
      detCoeff k c - conv k (fun i => (c i).now) (fun i => (a i).second) +
      conv k (fun i => (a i).back) (fun i => (a i).fwd) -
      d*conv k (fun i => (a i).now) (fun i => (a i).second) +
      pairs k (fun i j => (a i).back*(c j).fwd + (a i).fwd*(c j).back -
        d*(a i).now*(c j).second) := by
  cases k <;> simp only [detCoeff, conv, pairs, carryWindow, Window.second, Window.back,
    Window.fwd] <;> ring1

/-- Full carry determinant after paying for within curvature. The scalar
    restoration input is for each of the four ordered pairs of widths. -/
theorem centered_carry_det {d : ℕ} (hd : 4 ≤ d) (k : Degree) (a c : Bool → Window)
    (han : ∀ i, 0 ≤ (a i).now) (haw : ∀ i, 0 ≤ (a i).second)
    (hfac : ∀ i, (d.factorial:ℚ)*(a i).now ≤ (c i).now)
    (hcross : 3*conv k (fun i => (c i).now) (fun i => (a i).second) ≤ detCoeff k c)
    (hrestore : ∀ i j, (d:ℚ)*(a i).now*(c j).second ≤
      (a i).back*(c j).fwd + (a i).fwd*(c j).back) :
    conv k (fun i => (a i).back) (fun i => (a i).fwd) +
      conv k (fun i => (a i).now) (fun i => (a i).second) ≤
      detCoeff k (fun i => carryWindow d (a i) (c i)) := by
  have hdq : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hdf : (d:ℚ) ≤ d.factorial := by exact_mod_cast Nat.self_le_factorial d
  have room (i : Bool) : ((d:ℚ)+1)*(a i).now ≤ 2*(c i).now := by
    have hm := mul_le_mul_of_nonneg_right (show (d:ℚ)+1 ≤ 2*d.factorial by linarith) (han i)
    linarith only [hm, hfac i]
  have weighted := pairs_mono k (fun i j => mul_le_mul_of_nonneg_right (room i) (haw j))
  have budget : ((d:ℚ)+1)*conv k (fun i => (a i).now) (fun i => (a i).second) ≤
      2*conv k (fun i => (c i).now) (fun i => (a i).second) := by
    cases k <;> simp only [conv, pairs] at * <;> linarith only [weighted]
  have rest := pairs_nonneg k (fun i j => sub_nonneg.mpr (hrestore i j))
  rw [centered_carry_expansion]
  linarith only [budget, rest, hcross]

/-- Assembly for the actual adjacent profiles. The child scalar determinants,
    factorial room and crossing-only curvature can be supplied independently. -/
theorem profiles_centered_carry_det {d : ℕ} {p q : ℚ} (k : Degree)
    (width : Bool → ℚ) (marks : Bool → ℕ) (a : Bool → Window) (f g : Window)
    (hd : 4 ≤ d) (hc : ∀ j, marks j ≤ d) (hp : 1 ≤ p)
    (hu : ∀ i, (d:ℚ)*p ≤ width i)
    (hv : ∀ i j, (d:ℚ)*p+marks j ≤ width i + 1)
    (ha : ∀ i, Growth (width i) q (a i)) (hf : Growth p q f) (hg : Growth (p+1) q g)
    (flc : 0 ≤ f.det) (glc : 0 ≤ g.det)
    (support : ∀ i, 0 < (a i).now → width i ≤ q ∧ 0 < f.now ∧ 0 < g.now)
    (haw : ∀ i, 0 ≤ (a i).second)
    (hfac : ∀ i, (d.factorial:ℚ)*(a i).now ≤ crossing d (marks i) f.now g.now)
    (hcross : 3*conv k (fun i => crossing d (marks i) f.now g.now)
        (fun i => (a i).second) ≤ detCoeff k (fun j => profWindow d (marks j) f g)) :
    conv k (fun i => (a i).back) (fun i => (a i).fwd) +
      conv k (fun i => (a i).now) (fun i => (a i).second) ≤
      detCoeff k (fun i => carryWindow d (a i) (profWindow d (marks i) f g)) := by
  apply centered_carry_det hd k a (fun j => profWindow d (marks j) f g)
    (fun i => le_trans (ha i).nonneg (ha i).mono_back) haw hfac hcross
  intro i j
  simpa only [Window.second, profWindow_back, profWindow_fwd] using
    profile_restoration hd (hc j) hp (hu i) (hv i j) (ha i) hf hg flc glc (support i)

end Dary.Carry
