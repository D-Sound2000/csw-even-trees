import Dary.CarryTailPayment

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.Carry.Tail Dary.Root.Scale

private theorem denominator_charge {P S T : ℚ} (ps : 0≤P) (p4 : P≤4) (ss : 256≤S) (st : S≤T) :
    (1/(15*S))*(T^2-P^2)≥P^2 := by
  have hS : 0<S := by linarith
  have sq : P^2≤16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr p4) (show 0≤4+P by linarith)]
  have sz : S^2≤T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr st) (show 0≤T+S by linarith)]
  have room : 15*S*P^2≤T^2-P^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤15*S by linarith),
      mul_nonneg (show 0≤S-256 by linarith) (show 0≤S by linarith),sq,sz,ss]
  change P^2≤(1/(15*S))*(T^2-P^2)
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (show 0<15*S by linarith)).2
  linarith only [room]

/-- Dividing the adjacent-width ratio by host capacity removes its leading
linear growth. Only p²/(t²-p²) remains at each clone/delete step. -/
theorem light_spread {k p s x : Nat} (prior : EarlierColumns 3 (by decide) k)
    (p0 : 0<p) (pk : p+1<k) (p4 : p≤4) (ss : 256≤s) (sx : s≤x) (close : 3*x≤5*s) :
    widthRatio (evenCount 3 (by decide)) p x ≤ (21/20)*((x:ℚ)/s)*widthRatio (evenCount 3 (by decide)) p s := by
  let F:=evenCount 3 (by decide)
  let w:=widthRatio F p
  let S:ℚ:=s
  let P:ℚ:=p
  let u:ℚ:=1/(15*S)
  have hS : 256≤S := by dsimp only [S];exact_mod_cast ss
  have sp : 0<S := by linarith
  have hp0 : 0<P := by dsimp only [P];exact_mod_cast p0
  have hp4 : P≤4 := by dsimp only [P];exact_mod_cast p4
  have un : 0≤u := one_div_nonneg.mpr (by linarith)
  have wp (n : Nat) : 0≤w n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bound (n : Nat) (h : s≤n) : w n/(n:ℚ) ≤ (1+u)^(n-s)*(w s/S) := by
    induction n,h using Nat.le_induction with
    | base => simp [S]
    | succ t st ih =>
      let T:ℚ:=t
      have st' : S≤T := by dsimp only [S,T];exact_mod_cast st
      have tp : 0<T := sp.trans_le st'
      have den : 0<T^2-P^2 := by nlinarith only [mul_pos (show 0<T-P by linarith) (show 0<T+P by linarith)]
      have qbound := denominator_charge hp0.le hp4 hS st'
      have eq : (1+stepRate P T)*(T^2-P^2)=T*(T+1) := by
        unfold stepRate; field_simp [den.ne'];ring1
      have localRate : (1+stepRate P T)*T≤(1+u)*(T+1) := by
        apply le_of_mul_le_mul_right _ den
        have a:=mul_le_mul_of_nonneg_left qbound (show 0≤T+1 by linarith)
        have b:=congrArg (·*T) eq
        dsimp only [u] at *
        linarith only [a,b]
      have inc:=source_step (d:=3) (by decide) prior p0 pk (by omega : p<t) (le_rfl : t≤t)
      have rat : w (t+1)/((t:ℚ)+1)≤(1+u)*(w t/(t:ℚ)) := by
        rw [←mul_div_assoc,div_le_div_iff₀ (show 0<(t:ℚ)+1 by linarith) tp]
        have first := mul_le_mul_of_nonneg_right inc tp.le
        have next := mul_le_mul_of_nonneg_right localRate (wp t)
        change w (t+1)*T≤(1+stepRate P T)*w t*T at first
        nlinarith only [first,next]
      rw [Nat.cast_succ,show t+1-s=(t-s)+1 by omega,pow_succ',mul_assoc]
      exact rat.trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have ueq : u*(15*S)=1 := div_mul_cancel₀ 1 (by linarith : 15*S≠0)
  have xroom : (3:ℚ)*(x:ℚ)≤5*S := by dsimp only [S];exact_mod_cast close
  have cost : ((x-s:Nat):ℚ)*u≤2/45 := by
    rw [Nat.cast_sub sx]
    apply le_of_mul_le_mul_right _ (show 0<15*S by linarith)
    change ((x:ℚ)-S)*u*(15*S)≤_
    rw [mul_assoc,ueq,mul_one]
    linarith only [xroom]
  have pow := power_majorant (z:=u) (A:=2/45) (x-s) 1 un (by decide) cost (by norm_num)
  norm_num at pow
  have tmp := (bound x sx).trans (mul_le_mul_of_nonneg_right (pow.trans (show (45/43:ℚ)≤21/20 by norm_num)) (div_nonneg (wp s) sp.le))
  have xp : 0<(x:ℚ) := by exact_mod_cast (by omega : 0<x)
  have out := (div_le_iff₀ xp).mp tmp
  exact out.trans_eq (by dsimp only [S]; ring1)

end Dary.Root.TernaryEndpoint
