import Dary.CarryTernaryRoom
import Dary.CarryNonstarCenter
import Dary.CarryTernaryTilt

namespace Dary.Carry

/-- Crossing curvature at a ternary carry pays for the total within
curvature. The sole small-host exception uses the zero within center. -/
theorem ternary_cross_payment (q : ℕ) (k : Degree) (m : Bool → ℕ) (a : Bool → Window)
    (f g : Window) (hc : ∀ i,m i≤3) (near : ∀ i j,m i≤m j+1)
    (fn : 0≤f.now) (gn : 0≤g.now) (hK : ∀ j,0≤childDet f g j)
    (wa : ∀ i,0≤(a i).second) (fac : ∀ i,6*(a i).now≤crossing 3 (m i) f.now g.now)
    (empty : q=2 → ∀ i, (a i).now=0)
    (hlocal : ∀ i,ternaryGain q*(a i).second≤
      projectQuad 1 (m i) f.now g.now f.det (polarDet f g) g.det) :
    conv k (fun i=>crossing 3 (m i) f.now g.now) (fun i=>(a i).second) +
      4*conv k (fun i=>(a i).now) (fun i=>(a i).second) ≤
      detCoeff k (fun i => profWindow 3 (m i) f g) := by
  let Z := fun i=>crossing 3 (m i) f.now g.now
  let A := fun i=>(a i).now
  let W := fun i=>(a i).second
  have zn i : 0≤Z i := crossing_nonneg fn gn
  have H := crossing_curvature (by decide : 2≤3) k m hc near f g fn gn (hK .zero) (hK .one) (hK .two)
  norm_num only [Nat.cast_ofNat,show 3-2=1 by decide,show (3:ℚ)-1=2 by norm_num] at H
  have M := pairs_mono k (fun i j => mul_le_mul_of_nonneg_left (hlocal j) (zn i))
  have F := pairs_mono k (fun i j => mul_le_mul_of_nonneg_right (fac i) (wa j))
  have nn : 0 ≤ conv k Z W := pairs_nonneg k (fun i j => mul_nonneg (zn i) (wa j))
  have mscale : ternaryGain q*conv k Z W ≤
      conv k Z (fun i => projectQuad 1 (m i) f.now g.now f.det (polarDet f g) g.det) := by
    cases k <;> simp only [conv,pairs,Z,W] at M ⊢ <;> linarith only [M]
  have fs : 6*conv k A W≤conv k Z W := by
    cases k <;> simp only [conv,pairs,Z,W,A] at F ⊢ <;> linarith only [F]
  change 2*conv k Z _ ≤ 3*detCoeff k _ at H
  change conv k Z W+4*conv k A W ≤ _
  by_cases h : q=2
  · have ze : conv k A W=0 := by
      cases k <;> simp [conv,pairs,A,empty h]
    rw [ze,mul_zero,add_zero]
    simp only [ternaryGain,if_pos h] at mscale
    linarith only [nn,mscale,H]
  · simp only [ternaryGain,if_neg h] at mscale
    linarith only [mscale,fs,H]

theorem ternary_centered {c p n : ℕ} (hp : 1≤p) (hc : c<3)
    (k : Degree) (m : Bool → ℕ) (u : Bool → ℕ) (a : Bool → Window) (f g : Window)
    (mh : ∀ i,m i≤3) (near : ∀ i j,m i≤m j+1) (hu : ∀ i,3*p≤u i)
    (hv : ∀ i j,3*p+m j≤u i+1)
    (ha : ∀ i,Growth (u i) n (a i)) (hf : Growth p n f) (hg : Growth ((p:ℚ)+1) n g)
    (hk : ∀ h,0≤childDet f g h) (hw : ∀ i,0≤(a i).second)
    (hs : ∀ i,0<(a i).now → (u i:ℚ)≤n ∧ 0<f.now ∧ 0<g.now)
    (fac : ∀ i,6*(a i).now≤crossing 3 (m i) f.now g.now)
    (empty : n=2 → ∀ i,(a i).now=0)
    (hl : ∀ i,ternaryGain n*(a i).second≤projectQuad 1 (m i) f.now g.now f.det (polarDet f g) g.det) :
    conv k (fun i=>(a i).back) (fun i=>(a i).fwd) +
      conv k (fun i=>(a i).now) (fun i=>(a i).second) ≤
      detCoeff k (fun i=>carryWindow 3 (a i) (profWindow 3 (m i) f g)) := by
  have rest (i j : Bool) : 3*(a i).now*(profWindow 3 (m j) f g).second ≤
      (a i).back*(profWindow 3 (m j) f g).fwd+(a i).fwd*(profWindow 3 (m j) f g).back := by
    simpa only [Window.second,profWindow_fwd,profWindow_back] using
      ternary_profile_restoration (mh j) hp (by exact_mod_cast hu i) (by exact_mod_cast hv i j)
        (ha i) hf hg (hk .zero) (hk .two) (hs i)
  have R := pairs_nonneg k (fun i j => sub_nonneg.mpr (rest i j))
  have pay := ternary_cross_payment n k m a f g mh near (hf.nonneg.trans hf.mono_back)
    (hg.nonneg.trans hg.mono_back) hk hw fac empty hl
  rw [centered_carry_expansion]
  change conv k _ _ + conv k _ _ ≤ detCoeff k _ - conv k
    (fun i=>crossing 3 (m i) f.now g.now) (fun i=>(a i).second) + _ - _ + _
  linarith only [pay,R]

end Dary.Carry
