import Dary.LeafTernarySeedTail

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.Root.Scale

private theorem positioned {k s x i j : Nat} (prior : EarlierColumns 3 (by decide) k)
    (ipos : 0<i) (jpos : 0<j) (ilt : i<k) (jlt : j<k) (jx : j≤x) :
    let C:=evenCount 3 (by decide)
    ((s:ℚ)+i)*((x:ℚ)-j)*((C i s:ℚ)*(C j x:ℚ)) ≤
      (s:ℚ)*x*((C i (s+1):ℚ)*(C j (x-1):ℚ)) := by
  let C:=evenCount 3 (by decide)
  have cl:=FarRoot.clone_prior (by decide) prior ipos ilt s
  have dl:=FarRoot.delete_prior (by decide) prior jpos jlt (by omega : 0<x)
  have c : ((s:ℚ)+i)*(C i s:ℚ)≤s*(C i (s+1):ℚ) := by exact_mod_cast cl
  have d : ((x:ℚ)-j)*(C j x:ℚ)≤x*(C j (x-1):ℚ) := by rw [←Nat.cast_sub jx];exact_mod_cast dl
  have pos : (0:ℚ)≤x-(j:ℚ) := by exact_mod_cast (sub_nonneg.mpr (show (j:ℤ)≤x by exact_mod_cast jx))
  have z:=mul_le_mul c d (mul_nonneg pos (Nat.cast_nonneg _)) (by positivity : (0:ℚ)≤s*(C i (s+1):ℚ))
  dsimp only
  change ((s:ℚ)+i)*((x:ℚ)-j)*((C i s:ℚ)*C j x)≤(s:ℚ)*x*((C i (s+1):ℚ)*C j (x-1))
  linarith only [z]

private theorem pure_room (s x j : ℚ) (ss : 256≤s) (large : 5*s≤4*x) (jv : j=3 ∨ j=4 ∨ j=5) :
    0≤2*j*(x-s-j)-x := by
  rcases jv with rfl|rfl|rfl <;> linarith only [large,ss]

private theorem mixed_room (s x j : ℚ) (ss : 256≤s) (large : 5*s≤4*x)
    (limit : 3*x≤5*s) (jv : j=3 ∨ j=4) :
    let D:=2*j*(x-s-j)-x
    21*x*(s+j)≤20*s*(D+x-j) := by
  have sq := mul_nonneg (show 0≤s-256 by linarith) (show 0≤s by linarith)
  have cross := mul_le_mul_of_nonneg_right large (show 0≤s by linarith)
  rcases jv with rfl|rfl <;> dsimp only <;> nlinarith only [sq,cross,limit,ss]

private theorem mixed_pay (s x j A B A' B' : ℚ) (spos : 0<s) (xpos : 0<x)
    (jpos : 0≤j) (ab : B≤A) (bpos : 0≤B) (ratio : 20*s*A≤21*x*B)
    (dpos : 0≤2*j*(x-s-j)-x) (room : 21*x*(s+j)≤20*s*(2*j*(x-s-j)-x+x-j))
    (old : (s+j)*(x-(j+1))*A≤s*x*A')
    (rev : (s+(j+1))*(x-j)*B≤s*x*B') :
    (2*s+1)*(A+B)≤(2*s)*(A'+B') := by
  let D:=2*j*(x-s-j)-x
  have credit : (s+j)*A≤(D+x-j)*B := by
    apply le_of_mul_le_mul_left _ (show 0<20*s by linarith)
    have l:=mul_le_mul_of_nonneg_right ratio (show 0≤s+j by linarith)
    have r:=mul_le_mul_of_nonneg_right room bpos
    dsimp only [D];nlinarith only [l,r]
  have slack:=mul_le_mul_of_nonneg_left ab dpos
  apply le_of_mul_le_mul_right _ xpos
  dsimp only [D] at credit
  nlinarith only [old,rev,slack,credit]

private theorem pure_pay (s x j B B' : ℚ) (xpos : 0<x) (bpos : 0≤B)
    (room : 0≤2*j*(x-s-j)-x) (old : (s+j)*(x-j)*B≤s*x*B') :
    (2*s+1)*B≤(2*s)*B' := by
  apply le_of_mul_le_mul_right _ xpos
  nlinarith only [mul_nonneg room bpos,old]

theorem small_seed_wide {k s x : Nat} (prior : EarlierColumns 3 (by decide) k)
    (p3 : 3≤k/3) (p4 : k/3≤4) (ss : 256≤s) (gap : s+2≤x) (wide : 5*s≤4*x)
    (limit : 3*x≤5*s) (mid : List Nat) (len : mid.length+2=3) (mins : ∀u∈mid,s≤u) :
    partitionScore 3 (by decide) k (s::x::mid) ≤ evenCount 3 (by decide) k (s::x::mid).sum ∨
    partitionScore 3 (by decide) k (s::x::mid) ≤ partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  let p:=k/3
  let P:ℚ:=p
  let f:=fun t=>(evenCount 3 (by decide) p t:ℚ)
  let g:=fun t=>(evenCount 3 (by decide) (p+1) t:ℚ)
  have pos (n : Nat) (h : p≤n) : 0<f n := by dsimp only [f];exact_mod_cast (evenCount_positive_iff (by decide : 2≤3) p n).2 h
  have sp : (0:ℚ)<s := by exact_mod_cast (by omega : 0<s)
  have xp : (0:ℚ)<x := by exact_mod_cast (by omega : 0<x)
  have fs := pos s (by dsimp [p];omega)
  have fx := pos x (by dsimp [p];omega)
  have ps : 0<P := by dsimp [P,p];exact_mod_cast (by omega : 0<k/3)
  have s256 : (256:ℚ)≤s := by exact_mod_cast ss
  have large : (5:ℚ)*s≤4*(x:ℚ) := by exact_mod_cast wide
  have endp : (3:ℚ)*x≤5*(s:ℚ) := by exact_mod_cast limit
  have jv : P=3 ∨ P=4 := by
    rcases (show p=3 ∨ p=4 by dsimp [p];omega) with h|h <;> simp [P,h]
  have spread:=light_spread (k:=k) prior (by omega : 0<k/3) (by omega) p4 ss (by omega : s≤x) limit
  change g x/f x ≤ 21/20*((x:ℚ)/s)*(g s/f s) at spread
  have spread' : 20*(s:ℚ)*(f s*g x)≤21*(x:ℚ)*(g s*f x) := by
    have r : g x/f x≤(21*(x:ℚ)*g s)/(20*(s:ℚ)*f s) := by
      field_simp [fs.ne',fx.ne',sp.ne'] at spread
      exact spread
    have h := (div_le_div_iff₀ fx (show 0<20*(s:ℚ)*f s by positivity)).1 r
    nlinarith only [h]
  have ord:=TP.ratios_ordered (d:=3) (by decide) prior (by omega : p+1<k) (by dsimp [p];omega : p≤s) (by omega : s≤x)
  change g s/f s≤g x/f x at ord
  have cmp:=(div_le_div_iff₀ fs fx).mp ord
  have p0 : 0<p := by dsimp [p];omega
  have pk : p+1<k := by dsimp [p];omega
  have px : p+1≤x := by dsimp [p];omega
  have pp := positioned (k:=k) (s:=s) (x:=x) prior p0 p0 (by omega) (by omega) (by omega)
  have ph := positioned (k:=k) (s:=s) (x:=x) prior p0 (by omega : 0<p+1) (by omega) pk px
  have hp := positioned (k:=k) (s:=s) (x:=x) prior (by omega : 0<p+1) p0 pk (by omega) (by omega)
  have hh := positioned (k:=k) (s:=s) (x:=x) prior (by omega : 0<p+1) (by omega : 0<p+1) pk pk px
  have room:=pure_room s x P s256 large (jv.imp_right Or.inl)
  have room' := pure_room s x (P+1) s256 large (by rcases jv with h|h <;> simp [h] <;> norm_num)
  have q0:=pure_pay s x P (f s*f x) _ xp (mul_nonneg fs.le fx.le) room pp
  have q1:=mixed_pay s x P (f s*g x) (g s*f x) _ _ sp xp ps.le (by linarith only [cmp])
    (mul_nonneg (Nat.cast_nonneg _) fx.le) spread' room (mixed_room s x P s256 large endp jv)
    (by simpa only [Nat.cast_succ] using ph) (by simpa only [Nat.cast_succ] using hp)
  have q2:=pure_pay s x (P+1) (g s*g x) _ xp (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) room'
    (by simpa only [Nat.cast_succ] using hh)
  apply grouped_step (by omega) gap mid len mins
  dsimp only [f,g,P,p] at q0 q1 q2
  exact ⟨by exact_mod_cast q0,by exact_mod_cast q1,by exact_mod_cast q2⟩

end Dary.Root.TernaryEndpoint
