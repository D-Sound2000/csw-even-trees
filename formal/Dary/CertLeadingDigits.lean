import Dary.CertStarTilt
import Dary.LeafTripleBounds

namespace Dary.CertStarTilt
open Profile

private theorem pair_rat {d : Nat} (hd : 2 ≤ d) (n : Nat) (hn : 1 ≤ n) :
    (evenCount d hd 2 n : ℚ) = (n:ℚ)*((n:ℚ)-1)/2 := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 2
  have t : n*(n-1)=2*n.choose 2 := by
    simpa [Nat.descFactorial_succ,Nat.mul_comm] using eq
  have tq : (n:ℚ)*((n:ℚ)-1)=2*(n.choose 2 : ℚ) := by
    simpa only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one,Nat.cast_ofNat] using
      (congrArg (fun n : Nat => (n:ℚ)) t)
  rw [Carry.evenCount_pair]
  linarith

private theorem choose3 {n : Nat} (hn : 2 ≤ n) :
    (n.choose 3 : ℚ) = ((n:ℚ)-2)*(n.choose 2 : ℚ)/3 := by
  have a := Nat.descFactorial_eq_factorial_mul_choose n 3
  have b := Nat.descFactorial_eq_factorial_mul_choose n 2
  have t : 3*n.choose 3=(n-2)*n.choose 2 := by
    rw [Nat.descFactorial_succ,b] at a
    norm_num [Nat.factorial] at a
    nlinarith only [a]
  have tq : (3:ℚ)*(n.choose 3:ℚ)=((n:ℚ)-2)*(n.choose 2:ℚ) := by
    simpa only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_ofNat] using congrArg (fun n : Nat => (n:ℚ)) t
  linarith

private theorem positive_scale {E R h l a f g F G : ℚ} (e : 0 ≤ E) (r : 0 ≤ R)
    (aa : 0 ≤ a) (ff : 0 ≤ f) (FF : 0 ≤ F)
    (upper : g ≤ a*h*f) (lower : a*l*F ≤ G) (geo : E*h ≤ R*l) :
    E*(g*F) ≤ R*(f*G) := by
  have u:= mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper FF) e
  have v:= mul_le_mul_of_nonneg_right geo (mul_nonneg aa (mul_nonneg ff FF))
  have w:= mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower ff) r
  nlinarith only [u,v,w]

/-- Uniform two-leaf digit bound, including small S where the lower host is
itself a star. The X bound is exactly the rounded outer-cutoff consequence. -/
theorem leading_two {d S X : Nat} (hd : 12 ≤ d) (hs : 10 ≤ S) (sx : S ≤ X)
    (geo : 20*X ≤ 21*(S+4)+20) :
    let F:=evenCount d (by omega)
    10*10001*(F 3 X*F 2 S) ≤ 19*10000*(F 2 X*F 3 S) := by
  have hd' : 2≤d := by omega
  let F := evenCount d hd'
  have geoQ : (20:ℚ)*X ≤ 21*((S:ℚ)+4)+20 := by exact_mod_cast geo
  have sQ : (10:ℚ) ≤ S := by exact_mod_cast hs
  have fpos : 0 ≤ (F 2 X : ℚ) := Nat.cast_nonneg _
  have Fpos : 0 ≤ (F 2 S : ℚ) := Nat.cast_nonneg _
  suffices h : (10*10001:ℚ)*((F 3 X:ℚ)*(F 2 S:ℚ)) ≤
      (19*10000:ℚ)*((F 2 X:ℚ)*(F 3 S:ℚ)) by exact_mod_cast h
  by_cases large : 13 ≤ S
  · let a:=2*Root.Triple.alpha d/3
    have ap : 0≤a := by
      exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt (Root.Triple.alpha_pos (d:=d) (by omega)))) (by norm_num)
    have fu : (F 3 X:ℚ) ≤ a*((X:ℚ)+1)*(F 2 X:ℚ) := by
      have h:= Root.Triple.tripleB_upper (d:=d) (by omega) X
      change (evenCount d hd' 3 X : ℚ) ≤ a*((X:ℚ)+1)*(evenCount d hd' 2 X:ℚ)
      rw [pair_rat _ _ (by omega)]
      dsimp [a,Root.Triple.tripleB] at h ⊢
      nlinarith only [h]
    have fl : a*((S:ℚ)-2)*(F 2 S:ℚ) ≤ (F 3 S:ℚ) := by
      have h:= Root.Triple.tripleB_lower (d:=d) (by omega) S
      change a*((S:ℚ)-2)*(evenCount d hd' 2 S:ℚ) ≤ (evenCount d hd' 3 S:ℚ)
      rw [pair_rat _ _ (by omega)]
      dsimp [a,Root.Triple.tripleB] at h ⊢
      nlinarith only [h]
    have hr : (13:ℚ) ≤ S := by exact_mod_cast large
    exact positive_scale (by norm_num) (by norm_num) ap fpos Fpos fu fl (by linarith only [geoQ,hr])
  · have fu : (F 3 X:ℚ) ≤ (1/3:ℚ)*((X:ℚ)-2)*(F 2 X:ℚ) := by
      have c : (F 3 X:ℚ) ≤ (X.choose 3:ℚ) := by exact_mod_cast profile_choose hd' (by decide : 0<3) X
      rw [choose3 (by omega : 2≤X)] at c
      change (F 3 X:ℚ) ≤ (1/3:ℚ)*((X:ℚ)-2)*(evenCount d hd' 2 X:ℚ)
      rw [Carry.evenCount_pair]
      linarith only [c]
    have fl : (1/3:ℚ)*((S:ℚ)-2)*(F 2 S:ℚ) ≤ (F 3 S:ℚ) := by
      change (1/3:ℚ)*((S:ℚ)-2)*(evenCount d hd' 2 S:ℚ) ≤ (evenCount d hd' 3 S:ℚ)
      rw [Carry.evenCount_pair,evenCount_star hd' (by decide : 2≤3) (by omega) (by omega),
        choose3 (by omega : 2≤S)]
      linarith
    exact positive_scale (by norm_num) (by norm_num) (by norm_num) fpos Fpos fu fl (by linarith only [geoQ,sQ])

/-- There is less slack for the one-leaf leading digit. All constants in the
endpoint comparison remain rational and the final statement is integral. -/
theorem leading_one {d S X : Nat} (hd : 12 ≤ d) (hs : 5 ≤ S) (sx : S ≤ X)
    (geo : 131*120*(X-1) ≤ 143*(144*(S+1)+1)) :
    let F:=evenCount d (by omega)
    100*10001*(F 2 X*F 1 S) ≤ 197*10000*(F 1 X*F 2 S) := by
  have hd' : 2≤d := by omega
  have xpos : 1≤X := by omega
  have q : (131*120:ℚ)*((X:ℚ)-1) ≤ 143*(144*((S:ℚ)+1)+1) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub xpos,Nat.cast_ofNat,Nat.cast_one] using
      (show ((131*120*(X-1):Nat):ℚ) ≤ ((143*(144*(S+1)+1):Nat):ℚ) by exact_mod_cast geo)
  have ss : (5:ℚ)≤S := by exact_mod_cast hs
  have spread : (100*10001:ℚ)*((X:ℚ)-1) ≤ (197*10000:ℚ)*((S:ℚ)-1) := by linarith only [q,ss]
  have c := mul_le_mul_of_nonneg_right spread
    (div_nonneg (mul_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℚ)) (Nat.cast_nonneg S)) (by norm_num : (0:ℚ) ≤ 2))
  simp only [evenCount_one]
  suffices h : (100*10001:ℚ)*((evenCount d hd' 2 X:ℚ)*S) ≤
      (197*10000:ℚ)*((X:ℚ)*(evenCount d hd' 2 S:ℚ)) by exact_mod_cast h
  rw [pair_rat _ _ xpos,pair_rat _ _ (by omega)]
  nlinarith only [c]

end Dary.CertStarTilt
