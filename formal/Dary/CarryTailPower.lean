import Dary.RootPower
namespace Dary.Carry.Tail

theorem reciprocal_majorant (u : ℚ) (hu : 0≤u) (n : ℕ) :
    (1+u)^n*(1-(n:ℚ)*u)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : (1+u)*(1-((n:ℚ)+1)*u)≤1-(n:ℚ)*u := by
      nlinarith only [mul_nonneg (show 0≤(n:ℚ)+1 by positivity) (sq_nonneg u)]
    have hh:=mul_le_mul_of_nonneg_left h (pow_nonneg (show (0:ℚ)≤1+u by linarith) n)
    linarith only [ih,hh]

/-- Rational exponential upper bound for an arbitrary number of factors.
Bernoulli first splits each increment into m equal subincrements. -/
theorem power_majorant {z A : ℚ} (n m : ℕ) (hz : 0≤z) (mpos : 0<m)
    (budget : (n:ℚ)*z≤A) (room : A<(m:ℚ)) :
    (1+z)^n≤((m:ℚ)/(m-A))^m := by
  let M : ℚ:=m
  let u := z/M
  have mp : 0<M := by dsimp [M]; exact_mod_cast mpos
  have up : 0≤u := div_nonneg hz mp.le
  have zu : M*u=z := mul_div_cancel₀ _ mp.ne'
  have unit : 1+z≤(1+u)^m := by
    have b:=Root.Power.bernoulli u up m
    change 1+M*u≤_ at b
    rwa [zu] at b
  have B:=(pow_le_pow_left₀ (show 0≤1+z by linarith) unit n)
  have neu := reciprocal_majorant u up n
  have den : 0<M-A := sub_pos.mpr room
  have quota : (1+u)^n≤M/(M-A) := by
    apply (le_div_iff₀ den).mpr
    have reduction : M-A≤M*(1-(n:ℚ)*u) := by linarith only [budget,congrArg (fun r=>(n:ℚ)*r) zu]
    have h := mul_le_mul_of_nonneg_left reduction (pow_nonneg (show 0≤1+u by linarith) n)
    have g := mul_le_mul_of_nonneg_left neu mp.le
    linarith only [h,g]
  have out :=pow_le_pow_left₀ (pow_nonneg (show 0≤1+u by linarith) n) quota m
  rw [←pow_mul,Nat.mul_comm,pow_mul] at B
  exact B.trans out

theorem spread_constant (n : ℕ) {z : ℚ} (hz : 0≤z) (budget : (n:ℚ)*z≤16/25) :
    (1+z)^n≤19/10 := by
  exact (power_majorant n 256 hz (by decide) budget (by norm_num)).trans (by norm_num)

theorem ternary_spread_constant (n : ℕ) {z : ℚ} (hz : 0≤z) (budget : (n:ℚ)*z≤11/20) :
    (1000001/1000000:ℚ)*(1+z)^n≤9/5 := by
  have h := power_majorant n 32 hz (by decide) budget (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤1000001/1000000)).trans (by norm_num)

end Dary.Carry.Tail
