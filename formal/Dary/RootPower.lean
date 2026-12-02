import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace Dary.Root.Power

theorem bernoulli (e : ℚ) (he : 0≤e) (n : Nat) : 1+(n:ℚ)*e≤(1+e)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0≤1+e by linarith)
    have c : 0≤(n:ℚ)*e*e := by positivity
    push_cast
    rw [pow_succ]
    linarith only [h,c]

/-- Discrete monotonicity used in the deletion and star bounds.
With a fixed nonnegative deficit a, (1-a/n)^n increases once n>a. -/
theorem missing_fraction_step (a : ℚ) (n : Nat) (ha : 0≤a) (hn : a<(n:ℚ)) :
    (((n:ℚ)-a)/n)^n ≤ ((((n:ℚ)+1)-a)/((n:ℚ)+1))^(n+1) := by
  let x : ℚ := n
  let u := (x-a)/x
  let v := (x+1-a)/(x+1)
  let e := a/((x+1)*(x-a))
  have xp : 0<x := lt_of_le_of_lt ha hn
  have hp : 0<x+1 := by linarith
  have sp : 0<x-a := sub_pos.mpr hn
  have ep : 0≤e := div_nonneg ha (mul_nonneg hp.le sp.le)
  have up : 0≤u := div_nonneg sp.le xp.le
  have vp : 0≤v := div_nonneg (by linarith) hp.le
  have prod : v=u*(1+e) := by
    dsimp [v,u,e]; field_simp [xp.ne',hp.ne',sp.ne']; ring1
  have cr : 1 ≤ (1+x*e)*v := by
    dsimp [v]
    rw [←mul_div_assoc,le_div_iff₀ hp]
    have gap : (1+x*e)*(x+1-a)-(x+1)=a^2/((x+1)*(x-a)) := by
      dsimp [e]; field_simp [hp.ne',sp.ne']; ring1
    have positive := div_nonneg (sq_nonneg a) (mul_nonneg hp.le sp.le)
    linarith only [gap,positive]
  have res : 1≤(1+e)^n*v := cr.trans (mul_le_mul_of_nonneg_right (bernoulli e ep n) vp)
  have g := mul_le_mul_of_nonneg_left res (pow_nonneg up n)
  change u^n≤v^(n+1)
  calc
    u^n = u^n*1 := (mul_one _).symm
    _ ≤ u^n*((1+e)^n*v) := g
    _ = v^(n+1) := by rw [pow_succ,prod,mul_pow]; ring1

theorem missing_fraction (a : ℚ) {m n : Nat} (ha : 0≤a) (hm : a<(m:ℚ)) (le : m≤n) :
    (((m:ℚ)-a)/m)^m ≤ (((n:ℚ)-a)/n)^n := by
  induction n,le using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have nn : (m:ℚ)≤n := by exact_mod_cast h
    simpa only [Nat.cast_succ] using ih.trans (missing_fraction_step a n ha (lt_of_lt_of_le hm nn))

theorem deletion_power {d : Nat} (hd : 4≤d) :
    (d:ℚ)^d ≤ 16*((d:ℚ)-2)^d := by
  have h := missing_fraction 2 (m:=4) (by decide) (by decide) hd
  have v : ((((4:Nat):ℚ)-2)/((4:Nat):ℚ))^4 = 1/16 := by norm_num
  rw [v,div_pow] at h
  have pos : 0<(d:ℚ) := by exact_mod_cast (show 0<d by omega)
  have hh := (le_div_iff₀ (pow_pos pos d)).mp h
  linarith

theorem star_power {j : Nat} (hj : 2≤j) :
    (j:ℚ)^j ≤ 4*((j:ℚ)-1)^j := by
  have h := missing_fraction 1 (m:=2) (by decide) (by decide) hj
  have v : ((((2:Nat):ℚ)-1)/((2:Nat):ℚ))^2 = 1/4 := by norm_num
  rw [v,div_pow] at h
  have pos : 0<(j:ℚ) := by exact_mod_cast (show 0<j by omega)
  have hh := (le_div_iff₀ (pow_pos pos j)).mp h
  linarith

end Dary.Root.Power
