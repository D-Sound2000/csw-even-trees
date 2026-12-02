import Dary.CarryTailZoom
namespace Dary.Carry.Tail
open Profile Root Root.Scale

theorem width_four {d K p s x : ℕ} (hd : 4≤d) (hi : d≤11) (hp : 3≤p)
    (prior : EarlierColumns d (by omega) K) (pk : p+1<K) (large : 24*p≤s) (sx : s≤x)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) :
    widthRatio (evenCount d (by omega)) p x≤(19/10:ℚ)*widthRatio (evenCount d (by omega)) p s := by
  by_cases scaled : d*floorWidth d≤p
  · exact (scaled_four hd hi prior pk scaled large sx near).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · have b := (floorWidth_bounds (show 3≤d by omega) hi).2.2
    exact direct_spread hd hp (by omega) prior pk large sx near

theorem three_small_size {p s x : ℕ} (hp : 5≤p) (ss : 64*p≤s)
    (near : 2*p*x<2*(p+1)*(s+p)+x) : 25*x≤34*s := by
  have pred : 2*p-1+1=2*p := by omega
  have eq:=congrArg (fun v=>v*x) pred
  dsimp only at eq
  have h : (2*p-1)*x<2*(p+1)*(s+p) := by nlinarith only [near,eq]
  have b:=Nat.mul_le_mul_left (p+1) ss
  have e : (2*p-1)*(25*x)≤(2*p-1)*(34*s) := by
    have hs:=Nat.mul_le_mul_right s hp
    have z:=congrArg (fun v=>v*s) pred
    dsimp only at z
    nlinarith only [h,b,hs,z]
  exact Nat.le_of_mul_le_mul_left e (by omega)

theorem width_three_small {K p s x : ℕ} (prior : EarlierColumns 3 (by decide) K)
    (hp : 5≤p) (hi : p≤23) (pk : p+1<K) (ss : 64*p≤s) (sx : s≤x)
    (near : 2*p*x<2*(p+1)*(s+p)+x) :
    widthRatio (evenCount 3 (by decide)) p x≤(3/2:ℚ)*widthRatio (evenCount 3 (by decide)) p s := by
  let e := (2*(p:ℚ)+194)/(64*(2*p-1))
  have pq : (5:ℚ)≤p := by exact_mod_cast hp
  have pmax : (p:ℚ)≤23 := by exact_mod_cast hi
  have den : (0:ℚ)<64*(2*p-1) := by linarith
  have ident : e*(64*(2*p-1))=2*p+194 := div_mul_cancel₀ _ den.ne'
  have e0 : 0≤e := div_nonneg (by linarith) den.le
  have hq : (2:ℚ)*p*x<2*(p+1)*(s+p)+x := by exact_mod_cast near
  have cap : (64:ℚ)*p≤s := by exact_mod_cast ss
  have gap : ((x-s:ℕ):ℚ)≤e*s := by
    rw [Nat.cast_sub sx]
    apply le_of_mul_le_mul_right _ den
    have h:=congrArg (fun z=>(s:ℚ)*z) ident
    have b:=mul_le_mul_of_nonneg_right cap (show 0≤2*(p:ℚ)+2 by linarith)
    dsimp only at h
    linarith only [hq,b,h]
  have norm : e*(64^2+64*p)≤(2/5:ℚ)*(64^2-1) := by
    apply le_of_mul_le_mul_right _ den
    have z:=congrArg (fun a=>a*(64^2+64*(p:ℚ))) ident
    dsimp only at z
    nlinarith only [z,pq,mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr pmax)]
  have B:=rate_budget (G:=64) (show (0:ℚ)<p by linarith) (by norm_num) cap (Nat.cast_nonneg _) gap e0
    (by norm_num : (0:ℚ)≤2/5) norm
  have z0:=stepRate_nonneg (s:=(s:ℚ)) (Nat.cast_nonneg p) (by exact_mod_cast (show p<s by omega))
  have marginal := (power_majorant (x-s) 32 z0 (by decide) B (by norm_num)).trans (by norm_num : ((32:ℚ)/(32-2/5))^32≤3/2)
  exact (source_spread (by decide : 2≤3) prior (by omega : 0<p) pk (by omega : p<s) sx).trans
    (mul_le_mul_of_nonneg_right marginal (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
end Dary.Carry.Tail
