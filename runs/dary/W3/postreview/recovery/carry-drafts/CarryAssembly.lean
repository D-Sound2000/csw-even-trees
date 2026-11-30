import Dary.CarryAmplify

namespace Dary.Carry

def childDet (f g : Window) : Degree → ℚ
  | .zero => f.det
  | .one => polarDet f g
  | .two => g.det

/-- Propagation at a mixed non-star carry from the two predecessor local
    invariants and the explicitly stated counting estimates on its rows. -/
theorem propagate_profiles {d : ℕ} {p q : ℚ} (width : Bool → ℚ) (m : Bool → ℕ)
    (a : Bool → Window) (f g : Window) (hd : 4 ≤ d) (hc : ∀ j, m j ≤ d)
    (hnear : ∀ i j, m i ≤ m j+1) (hp : 1 ≤ p) (hu : ∀ i, (d:ℚ)*p ≤ width i)
    (hv : ∀ i j, (d:ℚ)*p+m j ≤ width i+1)
    (ha : ∀ i, Growth (width i) q (a i)) (hf : Growth p q f) (hg : Growth (p+1) q g)
    (hk : ∀ k, 0 ≤ childDet f g k) (hw : ∀ i, 0 ≤ (a i).second)
    (hs : ∀ i, 0 < (a i).now → width i ≤ q ∧ 0 < f.now ∧ 0 < g.now)
    (hfac : ∀ i, (d.factorial:ℚ)*(a i).now ≤ crossing d (m i) f.now g.now)
    (xs : List (ℚ × ℚ)) (hlen : xs.length = d-2) (hx : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (room : ∀ z ∈ xs, 2*z.1 ≤ f.now ∧ 2*z.2 ≤ g.now)
    (lower : ∀ i, (a i).second ≤ weightedQuad (rationalMarks xs) (m i) (childDet f g))
    (v : ℕ) (old : ℚ)
    (hprev : old ≤ weightedQuad (fun j => crossing (d-2) j (a false).now (a true).now)
      v (fun k => detCoeff k a)) :
    let y := fun i => carryWindow d (a i) (profWindow d (m i) f g)
    (∀ k, 0 ≤ detCoeff k y) ∧
    old + oneSlot (d-2+1) v (a false).now (a true).now (a false).second (a true).second ≤
      weightedQuad (fun j => crossing (d-2) j (a false).now (a true).now) v
        (fun k => detCoeff k y) := by
  let y := fun i => carryWindow d (a i) (profWindow d (m i) f g)
  have hfn := le_trans hf.nonneg hf.mono_back
  have hgn := le_trans hg.nonneg hg.mono_back
  have amp (i : Bool) := amplified_lower_invariant hd xs hlen f.now g.now hfn hgn hx room
    (childDet f g) hk (a i).second (hw i) (lower i)
  have h₀ (k : Degree) := crossing_curvature_three hd k m hc hnear f g hfn hgn
    (hk .zero) (hk .one) (hk .two) _ hw amp
  have det (k : Degree) := profiles_centered_carry_det k width m a f g hd hc hp hu hv ha hf hg
    (hk .zero) (hk .two) hs hw hfac (h₀ k)
  have an (i : Bool) := le_trans (ha i).nonneg (ha i).mono_back
  constructor
  · intro k
    exact le_trans (add_nonneg (pairs_nonneg k (fun i j =>
      mul_nonneg (sub_nonneg.mpr (ha i).mono_back) (sub_nonneg.mpr (ha j).mono_fwd)))
      (pairs_nonneg k (fun i j => mul_nonneg (an i) (hw j)))) (det k)
  · exact carry_host_propagation (d-2) v a y old an hw det hprev

end Dary.Carry