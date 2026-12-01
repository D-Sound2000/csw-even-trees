import Dary.CarryTailPayment
namespace Dary.Carry.Tail
open Profile Root Root.Scale

private theorem four_size {d p s x : ℕ} (hd : 4≤d) (hp : 3≤p) (ss : 24*p≤s)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) : 16*x≤25*s := by
  have h:=direct_near hd hp near
  have e:=Nat.mul_le_mul_right (s+p) (show 2*p+3≤3*p by omega)
  have z : p*(2*x)<p*(3*(s+p)) := by nlinarith only [h,e]
  have tiny:=Nat.lt_of_mul_lt_mul_left z
  omega

/-- Large-minimum tail for all four through eleven children at the root,
with d fixed as the permitted maximum arity throughout the induction. -/
theorem four_to_eleven {d k s y : ℕ} (hd : 4≤d) (dhi : d≤11) (prior : EarlierColumns d (by omega) k)
    (mid : List ℕ) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hp : 3≤k/d) (pk : k/d+1<k) (large : 24*(k/d)≤s)
    (near : (d-1)*(k/d)*(y+1)<(d-1)*(k/d+1)*(s+k/d)+(y+1)) :
    partitionScore d (by omega) k (s::(y+1)::mid)≤partitionScore d (by omega) k ((s+1)::y::mid) := by
  let p:=k/d
  let x:=y+1
  have s24 : (24:ℚ)*p≤s := by exact_mod_cast large
  have bound : 16*x≤25*s := four_size hd hp large near
  have qx : (16:ℚ)*x≤25*s := by exact_mod_cast bound
  let L:ℚ:=if p=3 then 576/245 else 192/83
  have lp : 1≤L := by dsimp [L];split <;> norm_num
  apply transfer_of_rates (show 3≤d by omega) prior mid len range sy (by omega) pk (by omega)
    (19/10) L (73/46) (by norm_num) lp (by norm_num) (width_four hd dhi hp prior pk large (by omega) near)
  · intro t st ty a ha
    have cap : 4*a+2≤x+4 := static_linear (by omega : 2≤d) hd (by dsimp [x];omega) ha
    have qa : (4:ℚ)*a+2≤x+4 := by exact_mod_cast cap
    refine ⟨by omega,?_⟩
    change L*((a:ℚ)+p-1)≤s
    dsimp only [L]
    split
    · rename_i eq
      have eq' : (p:ℚ)=3 := by exact_mod_cast eq
      linarith only [qx,s24,qa,eq']
    · linarith only [qx,s24,qa]
  · intro t st ty
    have tt : (t:ℚ)≤x := by exact_mod_cast (show t≤x by dsimp [x]; omega)
    change (t:ℚ)-p+1≤(73/46)*((s:ℚ)-p+1)
    linarith only [tt,qx,s24]
  · change 4*(73/46:ℚ)^p≤(2-19/10)*(L^p)^(d-2)
    by_cases is3 : p=3
    · rw [show L=576/245 by simp [L,is3],is3]
      exact paid_power (B:=69/20) (h:=2) (i:=3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by omega) le_rfl (by norm_num) (by norm_num)
    · rw [show L=192/83 by simp [L,is3]]
      exact paid_power (B:=3) (h:=2) (i:=4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by dsimp [p] at *; omega) (by norm_num) (by norm_num)

/-- The long ternary tail begins at 12p, after ternary digit rescaling. -/
theorem three_scaled {k s y : ℕ} (prior : EarlierColumns 3 (by decide) k)
    (mid : List ℕ) (len : mid.length+2=3) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hp : 24≤k/3) (pk : k/3+1<k) (large : 12*(k/3)≤s)
    (near : 2*(k/3)*(y+1)<2*(k/3+1)*(s+k/3)+(y+1)) :
    partitionScore 3 (by decide) k (s::(y+1)::mid)≤partitionScore 3 (by decide) k ((s+1)::y::mid) := by
  let p:=k/3
  let x:=y+1
  have cut : 47*x<50*(s+p) := CertStarTilt.far_ratio (by decide) (by omega) near (by omega)
  have size : 25*x≤29*s := by dsimp only [p] at *; omega
  have qx : (25:ℚ)*x≤29*s := by exact_mod_cast size
  have ss : (12:ℚ)*p≤s := by exact_mod_cast large
  apply transfer_of_rates (by decide : 3≤3) prior mid len range sy (by omega) pk (by omega)
    (9/5) 2 (6/5) (by norm_num) (by norm_num) (by norm_num) (scaled_three prior pk hp large (by omega) near)
  · intro t st ty a ha
    have ax : 3*a+2≤x+3 := static_linear (by decide : 2≤3) le_rfl (by dsimp [x]; omega) ha
    have qa : (3:ℚ)*a+2≤x+3 := by exact_mod_cast ax
    refine ⟨by omega,?_⟩
    change 2*((a:ℚ)+p-1)≤s
    linarith only [qx,qa,ss]
  · intro t st ty
    have tt : (t:ℚ)≤x := by exact_mod_cast (show t≤x by dsimp [x]; omega)
    change (t:ℚ)-p+1≤(6/5)*((s:ℚ)-p+1)
    linarith only [tt,qx,ss]
  · exact paid_power (B:=5/3) (h:=1) (i:=6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by omega) (by norm_num) (by norm_num)

/-- The finite block of ternary widths has a distinct 64p tail, uniformly
over all larger host capacities. -/
theorem three_small {k s y : ℕ} (prior : EarlierColumns 3 (by decide) k)
    (mid : List ℕ) (len : mid.length+2=3) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hp : 5≤k/3) (hi : k/3≤23) (pk : k/3+1<k) (large : 64*(k/3)≤s)
    (near : 2*(k/3)*(y+1)<2*(k/3+1)*(s+k/3)+(y+1)) :
    partitionScore 3 (by decide) k (s::(y+1)::mid)≤partitionScore 3 (by decide) k ((s+1)::y::mid) := by
  let p:=k/3
  let x:=y+1
  have size : 25*x≤34*s := three_small_size hp large near
  have qx : (25:ℚ)*x≤34*s := by exact_mod_cast size
  have ss : (64:ℚ)*p≤s := by exact_mod_cast large
  apply transfer_of_rates (by decide : 3≤3) prior mid len range sy (by omega) pk (by omega)
    (3/2) (213/100) (137/100) (by norm_num) (by norm_num) (by norm_num)
    (width_three_small prior hp hi pk large (by omega) near)
  · intro t st ty a ha
    have ax : 3*a+2≤x+3 := static_linear (by decide : 2≤3) le_rfl (by dsimp [x]; omega) ha
    have qa : (3:ℚ)*a+2≤x+3 := by exact_mod_cast ax
    refine ⟨by omega,?_⟩
    change (213/100)*((a:ℚ)+p-1)≤s
    linarith only [qx,qa,ss]
  · intro t st ty
    have tt : (t:ℚ)≤x := by exact_mod_cast (show t≤x by dsimp [x]; omega)
    change (t:ℚ)-p+1≤(137/100)*((s:ℚ)-p+1)
    linarith only [tt,qx,ss]
  · exact paid_power (B:=31/20) (h:=1) (i:=5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) hp (by norm_num) (by norm_num)
end Dary.Carry.Tail
