import Dary.RootTelescope
import Dary.CarryRegular

namespace Dary.Root.Telescope
open Carry

/-- Source local regularity includes all three determinants used by the telescopes. -/
theorem source_curvatures {d K j : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (hj : 0<j) (small : j+1<K) (t : Nat) :
    let f := fun i => (Profile.evenCount d (by omega) j i : ℚ)
    let g := fun i => (Profile.evenCount d (by omega) (j+1) i : ℚ)
    0≤curvature f t ∧ 0≤mixedCurvature f g t ∧ 0≤curvature g t := by
  have L := (regular_below hd (by omega) prior j hj small (t+1) (by omega)).1
  have a := L .zero
  have b := L .one
  have c := L .two
  simp [detCoeff,conv,pairs,rowWindow,countWindow,show t+1+1=t+2 by omega] at a b c
  dsimp [curvature,mixedCurvature]
  constructor
  · nlinarith only [a]
  constructor
  · nlinarith only [b]
  · nlinarith only [c]

theorem pure_pay (f v : Nat → ℚ) {s y : Nat} (sy : s≤y)
    (support : ∀ t, s≤t → t≤y+1 → f t≠0)
    (pay : ∀ t, s≤t → t<y → v (t+1)-v t ≤ f s*f y*(curvature f t/(f t*f (t+1)))) :
    v y-v s ≤ f (s+1)*f y-f s*f (y+1) := by
  have H := telescope_pay (fun t => f s*f y*rate f t) v sy (fun t hs hy => by
    change _ ≤ f s*f y*rate f t - f s*f y*rate f (t+1)
    rw [←mul_sub,scalar_step _ _ (support _ (by omega) (by omega)) (support _ (by omega) (by omega))]
    exact pay _ hs hy)
  have lo := support s (by omega) (by omega)
  have hi := support y (by omega) (by omega)
  have e : f s*f y*rate f s-f s*f y*rate f y = f (s+1)*f y-f s*f (y+1) := by
    unfold rate; field_simp; ring1
  exact e ▸ H

private theorem pure_nonneg (f : Nat → ℚ) {s y : Nat} (sy : s≤y)
    (positive : ∀ t, s≤t → t≤y+1 → 0<f t)
    (concave : ∀ t, s≤t → t<y → 0≤curvature f t) :
    f s*f (y+1) ≤ f (s+1)*f y := by
  have h := pure_pay f (fun _ => 0) sy (fun t hs hy => (positive t hs hy).ne') (fun t hs hy => by
    rw [sub_self]
    have h0 := positive s (by omega) (by omega)
    have h1 := positive y (by omega) (by omega)
    have h2 := positive t (by omega) (by omega)
    have h3 := positive (t+1) (by omega) (by omega)
    exact mul_nonneg (mul_nonneg h0.le h1.le) (div_nonneg (concave _ hs hy) (mul_nonneg h2.le h3.le)))
  linarith

theorem bracket_increasing {rs rm ry rt ru rho : ℚ} (sm : rs ≤ rm) (uy : ru ≤ ry)
    (spread : rt ≤ rho*rs) :
    (2-rho)*rs ≤ rm+rs+ry-rt-ru := by linarith
theorem bracket_decreasing {rs rm ry rt ru rx rho : ℚ} (mx : rx ≤ rm) (yx : rx ≤ ry)
    (st : rt ≤ rs) (spread : ru≤rho*rx) :
    (2-rho)*rx ≤ rm+rs+ry-rt-ru := by linarith

private theorem mixed_nonneg (f g : Nat → ℚ) {s y m : Nat} (sy : s≤y) (m0 : 0<f m)
    (pos : ∀ t, s≤t → t≤y+1 → 0<f t)
    (concave : ∀ t, s≤t → t<y → 0≤curvature f t ∧ 0≤mixedCurvature f g t)
    (bracket : ∀ t, s≤t → t<y → 0≤ratio f g m+ratio f g s+ratio f g y-ratio f g t-ratio f g (t+1)) :
    oneHigh f g s (y+1) m ≤ oneHigh f g (s+1) y m := by
  have h := mixed_pay f g (fun _ => 0) sy m0.ne' (fun t hs ht => (pos t hs ht).ne')
    (fun t hs hy => by
      rw [sub_self]
      obtain ⟨c,j⟩ := concave t hs hy
      have sp := pos s (by omega) (by omega)
      have yp := pos y (by omega) (by omega)
      have t0 := pos t (by omega) (by omega)
      have t1 := pos (t+1) (by omega) (by omega)
      exact mul_nonneg (mul_nonneg (mul_nonneg m0.le sp.le) yp.le)
        (div_nonneg (add_nonneg j (mul_nonneg (bracket _ hs hy) c)) (mul_nonneg t0.le t1.le)))
  linarith

/-- All four degrees of the three-slot crossing gain, assuming twofold spread
and TP2 on a positive-support interval. -/
theorem three_nondecreasing (f g : Nat → ℚ) {s y m : Nat} (sy : s≤y)
    (ms : s≤m) (my : m≤y+1)
    (pos : ∀ t, s≤t → t≤y+1 → 0<f t ∧ 0<g t)
    (ordered : ∀ a b, s≤a → a≤b → b≤y+1 → ratio f g a≤ratio f g b)
    (spread : ratio f g (y+1)≤2*ratio f g s)
    (concave : ∀ t, s≤t → t<y → 0≤curvature f t ∧ 0≤mixedCurvature f g t ∧ 0≤curvature g t) :
    f s*f (y+1)*f m ≤ f (s+1)*f y*f m ∧
    oneHigh f g s (y+1) m ≤ oneHigh f g (s+1) y m ∧
    oneHigh g f s (y+1) m ≤ oneHigh g f (s+1) y m ∧
    g s*g (y+1)*g m ≤ g (s+1)*g y*g m := by
  have fp (t) (hs : s≤t) (hy : t≤y+1) := (pos t hs hy).1
  have gp (t) (hs : s≤t) (hy : t≤y+1) := (pos t hs hy).2
  have rev (a b : Nat) (hs : s≤a) (ab : a≤b) (hy : b≤y+1) : ratio g f b≤ratio g f a := by
    have o := ordered a b hs ab hy
    unfold ratio at o ⊢
    apply (div_le_div_iff₀ (gp b (by omega) hy) (gp a hs (by omega))).mpr
    have e := (div_le_div_iff₀ (fp a hs (by omega)) (fp b (by omega) hy)).mp o
    linarith
  have sp : ratio g f s≤2*ratio g f (y+1) := by
    unfold ratio at spread ⊢
    rw [←mul_div_assoc,div_le_div_iff₀ (gp s (by omega) (by omega)) (gp (y+1) (by omega) (by omega))]
    rw [←mul_div_assoc,div_le_div_iff₀ (fp (y+1) (by omega) (by omega)) (fp s (by omega) (by omega))] at spread
    nlinarith only [spread]
  refine ⟨mul_le_mul_of_nonneg_right (pure_nonneg f sy fp (fun t hs hy => (concave _ hs hy).1)) (fp _ ms my).le,
    mixed_nonneg f g sy (fp _ ms my) fp (fun t hs hy => ⟨(concave _ hs hy).1,(concave _ hs hy).2.1⟩) ?_,
    mixed_nonneg g f sy (gp _ ms my) gp ?_ ?_,
    mul_le_mul_of_nonneg_right (pure_nonneg g sy gp (fun t hs hy => (concave _ hs hy).2.2)) (gp _ ms my).le⟩
  · intro t h0 h1
    simpa using bracket_increasing (rho:=2) (ordered _ _ (by omega) ms my)
      (ordered _ _ (by omega) (by omega) (by omega) : ratio f g (t+1)≤ratio f g y)
      ((ordered t _ h0 (by omega) (by omega)).trans spread)
  · intro t h0 h1
    have e : mixedCurvature g f t=mixedCurvature f g t := by unfold mixedCurvature; ring1
    rw [e]; exact ⟨(concave _ h0 h1).2.2,(concave _ h0 h1).2.1⟩
  · intro t h0 h1
    simpa using bracket_decreasing (rho:=2) (rev m (y+1) ms my (by omega))
      (rev y (y+1) sy (by omega) (by omega)) (rev s t (by omega) h0 (by omega))
      ((rev s (t+1) (by omega) (by omega) (by omega)).trans sp)

end Dary.Root.Telescope
