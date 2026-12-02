import Dary.RootNormalizedPayment

namespace Dary.Root.Telescope
open Profile Carry

theorem light_source (f g : Nat → ℚ) (xs : List Nat) :
    lightMass (xs.map fun i=>(f i,g i))=Dense.product f xs := by
  simp [lightMass,Dense.product,List.map_map,Function.comp_def]

private theorem minimum_product (f : Nat → ℚ) (s : Nat) (xs : List Nat)
    (pos : 0≤f s) (higher : ∀u∈xs,f s≤f u) :
    f s^xs.length ≤ Dense.product f xs := by
  induction xs with
  | nil => simp [Dense.product]
  | cons x xs ih =>
    have nx := higher x (by simp)
    have tail := ih (fun u hu=>higher u (by simp [hu]))
    rw [List.length_cons,pow_succ']
    exact mul_le_mul nx tail (pow_nonneg pos _) (pos.trans nx)

/-- Sufficient product-and-capacity criterion for arbitrary d and every
mixed digit. The signed lower weights vanish automatically below support. -/
theorem source_mass_transfer {d k s y : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) k)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hj : 0<k/d) (hlt : k/d+1<k) (support : k/d+1≤s)
    (rho : ℚ) (hr : rho≤2)
    (spread : Scale.widthRatio (evenCount d (by omega)) (k/d) (y+1) ≤
      rho*Scale.widthRatio (evenCount d (by omega)) (k/d) s)
    (caps : ∀ t, s≤t → t<y → ∀a∈staticCap d (t+1),a≤s)
    (mass : let f:=fun u=>(evenCount d (by omega) (k/d) u:ℚ)
      ∀ t,s≤t → t<y →
        4*f t*Dense.product f (staticCap d (t+1))≤(2-rho)*(f s)^(d-1)) :
    partitionScore d (by omega) k (s::(y+1)::mid) ≤ partitionScore d (by omega) k ((s+1)::y::mid) := by
  let F:=evenCount d (by omega)
  let p:=k/d
  let f:=fun i=>(F p i:ℚ)
  let g:=fun i=>(F (p+1) i:ℚ)
  let w:=ratio f g s
  let delta := (2-rho)/4
  cases mid with
  | nil => simp at len; omega
  | cons m tail =>
    have ⟨ms,my⟩ := range m (by simp)
    apply source_paid hd prior tail sy ms my hj hlt support
    dsimp only
    intro t st ty
    let small:=staticCap d (t+1)
    let rows:=fun i=>(f i,g i)
    have lsmall : small.length=d-2 := static_length (by omega) _
    have eq0 : tail.length+3=d := by simpa only [List.length_cons] using len
    have inf (u v) (le : u≤v) : f u≤f v := by dsimp only [f,F]; exact_mod_cast evenCount_mono (by omega : 2≤d) p le
    have pos (u) (su : s≤u) : 0<f u ∧ 0<g u := by
      constructor
      · dsimp only [f,g,F]; exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) p u).mpr (by dsimp [p]; omega)
      · dsimp only [f,g,F]; exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) (p+1) u).mpr (by dsimp [p]; omega)
    have fs := (pos s le_rfl).1
    have ft := (pos t st).1
    have wpos : 0<w := div_pos (pos _ le_rfl).2 fs
    have dn : 0≤delta := by dsimp [delta]; linarith
    have ord (a b) (ha : s≤a) (ab : a≤b) (_ : b≤y+1) : ratio f g a≤ratio f g b :=
      TP.ratios_ordered hd prior hlt (by dsimp [p] at *; omega : p≤a) ab
    have kk := source_curvatures hd prior hj hlt t
    change 0≤curvature f t ∧ 0≤mixedCurvature f g t ∧ 0≤curvature g t at kk
    let A:=delta*(f m*f s/f t)
    have Apos : 0≤A := mul_nonneg dn (div_nonneg (mul_nonneg (pos m ms).1.le fs.le) ft.le)
    have slot := supported_room f g ms my st ty (fun u su _=>pos u su) (inf _ _ (by omega)) ord rho hr spread kk
    change weightedQuad (rationalMarks (small.map rows)) (k%d) (quadAt f g t)≤
      applyRows (tail.map rows) (term3 f g s y m t) (k%d)
    apply normalize_payment (small.map rows) (tail.map rows) _ _ w A wpos.le Apos
      (by simp only [List.length_map]; omega) _ _ _ _ slot
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      have tp := Scale.source_order hd prior hlt a s (caps t st ty a ha)
      refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,?_⟩
      change g a≤f a*(g s/f s)
      rw [←mul_div_assoc,le_div_iff₀ fs]
      dsimp only [f,g,F,p]
      exact_mod_cast tp.trans (le_of_eq (Nat.mul_comm _ _))
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      have sa := (range a (by simp [ha])).1
      have tp := Scale.source_order hd prior hlt s a sa
      refine ⟨Nat.cast_nonneg _,?_⟩
      change f a*(g s/f s)≤g a
      rw [←mul_div_assoc,div_le_iff₀ fs]
      dsimp only [f,g,F,p]
      exact_mod_cast (Nat.mul_comm _ _).le.trans tp
    · change lightMass (small.map rows)≤lightMass (tail.map rows)*A
      dsimp only [rows]
      rw [light_source,light_source]
      have large := minimum_product f s (m::tail) fs.le (fun u hu=>inf s u (range _ hu).1)
      change f s^(tail.length+1)≤f m*Dense.product f tail at large
      have pow := mul_le_mul_of_nonneg_right large fs.le
      have cash := mass t st ty
      change 4*f t*Dense.product f small≤(2-rho)*f s^(d-1) at cash
      rw [show d-1=tail.length+1+1 by omega,pow_succ] at cash
      have all := mul_le_mul_of_nonneg_left pow (show 0≤2-rho by linarith)
      have denom : A*f t=delta*(f m*f s) := by dsimp [A]; field_simp [ft.ne']
      apply le_of_mul_le_mul_right (a:=f t) _ ft
      rw [mul_assoc (Dense.product f tail),denom]
      dsimp only [delta]
      linarith only [cash,all]
    · intro e
      cases e
      · exact kk.1
      · exact kk.2.1
      · exact kk.2.2

theorem amplified_transfer {d k s y : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) k)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hj : 0<k/d) (hlt : k/d+1<k) (support : k/d+1≤s)
    (rho : ℚ) (hr : rho≤2)
    (spread : Scale.widthRatio (evenCount d (by omega)) (k/d) (y+1) ≤
      rho*Scale.widthRatio (evenCount d (by omega)) (k/d) s)
    (D : Nat) (credit : 4≤(2-rho)*(1+((k/d:Nat):ℚ)/s)^D)
    (caps : ∀ t, s≤t → t<y → ∀a∈staticCap d (t+1),a≤s)
    (slack : ∀ t,s≤t → t<y → t+(staticCap d (t+1)).sum+D≤s*(d-1)) :
    partitionScore d (by omega) k (s::(y+1)::mid) ≤ partitionScore d (by omega) k ((s+1)::y::mid) := by
  let f:=fun u=>(evenCount d (by omega) (k/d) u:ℚ)
  apply source_mass_transfer hd prior mid len range sy hj hlt support rho hr spread caps
  dsimp only
  intro t st ty
  let small:=staticCap d (t+1)
  have lsmall : small.length=d-2 := static_length (by omega) _
  have eq : (t::small).length=d-1 := by simp only [List.length_cons,lsmall]; omega
  have sl : (t::small).sum+D≤s*(t::small).length := by rw [eq]; exact slack t st ty
  have inc := Dense.product_budget hd prior hj hlt (by omega) (t::small) sl
  dsimp only at inc
  rw [eq] at inc
  change (1+((k/d:Nat):ℚ)/s)^D*(f t*Dense.product f small)≤f s^(d-1) at inc
  have np := Dense.product_nonneg f (fun _=>Nat.cast_nonneg _) small
  have p := mul_le_mul_of_nonneg_right credit (mul_nonneg (show 0≤f t from Nat.cast_nonneg _) np)
  have q := mul_le_mul_of_nonneg_left inc (show 0≤2-rho by linarith)
  change 4*f t*Dense.product f small≤(2-rho)*f s^(d-1)
  linarith only [p,q]

end Dary.Root.Telescope
