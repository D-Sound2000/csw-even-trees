import Dary.RootCoefficient

namespace Dary.Root.Telescope
open Carry

theorem inv_ratio (f g : Nat → ℚ) (t : Nat) : ratio g f t = (ratio f g t)⁻¹ := by
  simp [ratio]

theorem supported_room (f g : Nat → ℚ) {s y m t : Nat} (ms : s≤m) (my : m≤y+1)
    (hs : s≤t) (hy : t<y)
    (pos : ∀ u, s≤u → u≤y+1 → 0<f u ∧ 0<g u)
    (mono : f (t+1)≤f y)
    (order : ∀ a b, s≤a → a≤b → b≤y+1 → ratio f g a≤ratio f g b)
    (rho : ℚ) (hr : rho≤2) (spread : ratio f g (y+1)≤rho*ratio f g s)
    (hK : 0≤curvature f t ∧ 0≤mixedCurvature f g t ∧ 0≤curvature g t) (b : Nat) :
    let w := ratio f g s
    let A := ((2-rho)/4)*(f m*f s/f t)
    weightedQuad (rationalMarks [(A,A*w)]) b (quadAt f g t)≤term3 f g s y m t b := by
  let r := ratio f g
  let A := f m*f s/f t
  have pr (v) (sv : s≤v) (vy : v≤y+1) : 0<r v :=
    div_pos (pos v sv vy).2 (pos v sv vy).1
  have pf := pos s (by omega) (by omega)
  have pfm := pos m ms my
  have pft := pos t hs (by omega)
  have pfu := pos (t+1) (by omega) (by omega)
  have pfy := pos y (by omega) (by omega)
  have ws := pr s (by omega) (by omega)
  have rx := pr (y+1) (by omega) (by omega)
  have rt := pr t (by omega) (by omega)
  have ru := pr (t+1) (by omega) (by omega)
  have ry := pr y (by omega) (by omega)
  have wm := order s m (by omega) ms my
  have rtMax := order t (y+1) hs (by omega) (by omega)
  have ruY := order (t+1) y (by omega) (by omega) (by omega)
  have sx := order s (y+1) (by omega) (by omega) (by omega)
  have rp : 1≤rho := by
    have H : r s≤rho*r s := sx.trans spread
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using H : 1*r s≤rho*r s) ws
  have Rpos : 0<rho := zero_lt_one.trans_le rp
  have apos : 0≤A := div_nonneg (mul_nonneg pfm.1.le pf.1.le) pft.1.le
  have base : A≤prefactor f s y m t := by
    unfold prefactor; dsimp only [A]
    rw [div_le_div_iff₀ pft.1 (mul_pos pft.1 pfu.1)]
    have a := mul_le_mul_of_nonneg_left mono (mul_nonneg (mul_nonneg pfm.1.le pf.1.le) pft.1.le)
    linarith only [a]
  have rel {v : Nat} (sv : s≤v) (vy : v≤y+1) : g v=r v*f v := by
    dsimp [r,ratio]; field_simp [(pos v sv vy).1.ne']
  have id : prefactor g s y m t =
      prefactor f s y m t*(r m*r s*r y/(r t*r (t+1))) := by
    unfold prefactor
    rw [rel ms my,rel (v:=s) (by omega) (by omega),rel (v:=y) (by omega) (by omega),
      rel (v:=t) hs (by omega),rel (v:=t+1) (by omega) (by omega)]
    ring1
  have rev : A*r s≤rho*prefactor g s y m t := by
    have bz := mul_le_mul_of_nonneg_right base ws.le
    apply bz.trans
    rw [id]
    have divbound : r s≤rho*(r m*r s*r y/(r t*r (t+1))) := by
      rw [←mul_div_assoc,le_div_iff₀ (mul_pos rt ru)]
      have up : r t≤rho*r m := rtMax.trans (spread.trans (mul_le_mul_of_nonneg_left wm Rpos.le))
      have prod := mul_le_mul up ruY ru.le (mul_nonneg Rpos.le (pr m ms my).le)
      have p := mul_le_mul_of_nonneg_left prod ws.le
      linarith only [p]
    have p := mul_le_mul_of_nonneg_left divbound (apos.trans base)
    linarith only [p]
  have brF : (2-rho)*r s≤bracket f g s y m t :=
    bracket_increasing wm ruY (rtMax.trans spread)
  have inverse (a b : Nat) (sa : s≤a) (ab : a≤b) (by' : b≤y+1) : ratio g f b≤ratio g f a := by
    rw [inv_ratio f g b,inv_ratio f g a]
    exact (inv_le_inv₀ (pr b (by omega) by') (pr a sa (by omega))).mpr (order a b sa ab by')
  have invSpread : ratio g f s≤rho*ratio g f (y+1) := by
    rw [inv_ratio f g s,inv_ratio f g (y+1),←div_eq_mul_inv,le_div_iff₀ rx]
    change (r s)⁻¹*r (y+1)≤rho
    apply (le_of_mul_le_mul_left (a:=r s) _ ws)
    rw [←mul_assoc,mul_inv_cancel₀ ws.ne',one_mul,mul_comm (r s)]
    exact spread
  have revB : (2-rho)*ratio g f (y+1)≤bracket g f s y m t :=
    bracket_decreasing (inverse m (y+1) ms my (by omega))
      (inverse y (y+1) (by omega) (by omega) (by omega)) (inverse s t (by omega) hs (by omega))
      ((inverse s (t+1) (by omega) (by omega) (by omega)).trans invSpread)
  have brG : 2-rho≤rho*r s*bracket g f s y m t := by
    rw [inv_ratio f g (y+1),←div_eq_mul_inv] at revB
    have p : 2-rho≤bracket g f s y m t*r (y+1) := (div_le_iff₀ rx).mp revB
    have nn : 0≤bracket g f s y m t := (div_nonneg (by linarith) rx.le).trans revB
    exact p.trans ((mul_le_mul_of_nonneg_left spread nn).trans (le_of_eq (mul_comm _ _)))
  obtain ⟨a,b',c,e⟩ := compact_constants ws rp hr apos base rev brF brG
  exact pays_slot f g s y m t _ _ a b' c e hK b

end Dary.Root.Telescope
