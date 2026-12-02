import Dary.CarryTailSpread
import Dary.CertOuterRoot
namespace Dary.Carry.Tail
open Profile Root Root.Scale

theorem rate_budget {j s N G e A : ℚ} (j0 : 0<j) (g1 : 1<G) (gs : G*j≤s)
    (non : 0≤N) (extra : N≤e*s) (e0 : 0≤e) (a0 : 0≤A)
    (norm : e*(G^2+G*j)≤A*(G^2-1)) : N*stepRate j s≤A := by
  have sj : j<s := (lt_mul_of_one_lt_left j0 g1).trans_le gs
  have sp :=j0.trans sj
  have den : 0<s^2-j^2 := by nlinarith only [mul_pos (sub_pos.mpr sj) (add_pos sp j0)]
  have a : G^2*(s+j^2)≤(G^2+G*j)*s := by
    nlinarith only [mul_le_mul_of_nonneg_left gs (mul_nonneg (by linarith : 0≤G) j0.le)]
  have b : (G^2-1)*s^2≤G^2*(s^2-j^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr gs) (add_nonneg sp.le (mul_nonneg (by linarith : 0≤G) j0.le))]
  unfold stepRate
  rw [←mul_div_assoc,div_le_iff₀ den]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by linarith : 0<G))
  have pay:=mul_le_mul_of_nonneg_right extra (mul_nonneg (sq_nonneg G) (add_nonneg sp.le (sq_nonneg j)))
  have ee:=mul_le_mul_of_nonneg_left a (mul_nonneg e0 sp.le)
  have nop:=mul_le_mul_of_nonneg_right norm (sq_nonneg s)
  have aa:=mul_le_mul_of_nonneg_left b a0
  linarith only [pay,ee,nop,aa]

theorem direct_near {d p s x : ℕ} (hd : 4≤d) (hp : 3≤p)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) : 2*p*x<(2*p+3)*(s+p) := by
  let A:=d-1
  have ap : 0<A*p := Nat.mul_pos (by dsimp [A]; omega) (by omega)
  apply CertStarTilt.far_ratio (by omega) ap near
  have pred : A*p-1+1=A*p := by omega
  have r := Nat.mul_le_mul_right p (show 3≤A by dsimp [A]; omega)
  have z := congrArg (fun a=>a*(2*p+3)) pred
  dsimp only at z
  nlinarith only [z,r,hp]

theorem direct_spread {d K p s x : ℕ} (hd : 4≤d) (hp : 3≤p) (hi : p≤32)
    (prior : EarlierColumns d (by omega) K) (pk : p+1<K) (ss : 24*p≤s) (sx : s≤x)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) :
    widthRatio (evenCount d (by omega)) p x≤(19/10:ℚ)*widthRatio (evenCount d (by omega)) p s := by
  have hx:=direct_near hd hp near
  have q : (2*p:ℚ)*x<(2*p+3)*(s+p) := by exact_mod_cast hx
  have hps : (24:ℚ)*p≤s := by exact_mod_cast ss
  have p3 : (3:ℚ)≤p := by exact_mod_cast hp
  have p32 : (p:ℚ)≤32 := by exact_mod_cast hi
  let j:ℚ:=p
  let e:ℚ:=(24+j)/(16*j)
  have den : 0<16*j := by dsimp [j]; positivity
  have ident : e*(16*j)=24+j := div_mul_cancel₀ _ den.ne'
  have gap : ((x-s:ℕ):ℚ)≤e*s := by
    rw [Nat.cast_sub sx]
    apply le_of_mul_le_mul_right _ den
    have lift:=congrArg (fun a=>(s:ℚ)*a) ident
    dsimp only [j] at *
    nlinarith only [lift,q,mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg p),
      mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr p3)]
  have jp : 0<j := by dsimp [j]; linarith
  have norm : e*(24^2+24*j)≤(16/25:ℚ)*(24^2-1) := by
    apply le_of_mul_le_mul_right _ den
    have zz:=congrArg (fun a=>(24^2+24*j)*a) ident
    dsimp only [j] at *
    nlinarith only [zz,p3,mul_nonneg (sub_nonneg.mpr p3) (sub_nonneg.mpr p32)]
  have budget := rate_budget (G:=24) jp (by norm_num) hps (Nat.cast_nonneg _) gap
    (show 0≤e from div_nonneg (by linarith : 0≤24+j) den.le) (by norm_num : (0:ℚ)≤16/25) norm
  have h:=source_spread (by omega : 2≤d) prior (by omega : 0<p) pk (by omega : p<s) sx
  exact h.trans (mul_le_mul_of_nonneg_right (spread_constant _ (stepRate_nonneg jp.le (by exact_mod_cast (show p<s by omega))) budget)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end Dary.Carry.Tail
