import Dary.RootScaleBudget
import Dary.RootGeometry
import Dary.CertNormalized
import Mathlib.Data.Nat.Choose.Basic

namespace Dary.Root.TermCredit
open Dary.CertNormalized Scale Geometry

private def cubic (t : Nat) (z : ℚ) :=
  1+(t:ℚ)*z+(t.choose 2:ℚ)*z^2+(t.choose 3:ℚ)*z^3

private theorem cubic_le_pow (t : Nat) (z : ℚ) (hn : 0≤z) : cubic t z≤(1+z)^t := by
  induction t with
  | zero => simp [cubic]
  | succ t ih =>
    have lift := mul_le_mul_of_nonneg_right ih (show 0≤1+z by linarith)
    have c : 0≤(t.choose 3:ℚ)*z^4 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)
    have e1 : (t+1).choose 2=t+t.choose 2 := by rw [Nat.choose_succ_succ t 1,Nat.choose_one_right]
    have e2 : (t+1).choose 3=t.choose 2+t.choose 3 := Nat.choose_succ_succ t 2
    rw [pow_succ]
    apply le_trans _ lift
    simp only [cubic,e1,e2,Nat.cast_succ,Nat.cast_add]
    linarith only [c]

private theorem matches_credit (t j H : Nat) (hn : 0<H) :
    (credit t j H:ℚ)=6*(H:ℚ)^3*cubic t ((j:ℚ)/H) := by
  have two := Nat.descFactorial_eq_factorial_mul_choose t 2
  have three := Nat.descFactorial_eq_factorial_mul_choose t 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.mul_one] at two three
  norm_num [Nat.factorial] at two three
  have two' : ((t-1:Nat):ℚ)*t=2*(t.choose 2:ℚ) := by exact_mod_cast two
  have three' : ((t-2:Nat):ℚ)*(((t-1:Nat):ℚ)*t)=6*(t.choose 3:ℚ) := by exact_mod_cast three
  have pos : (H:ℚ)≠0 := by exact_mod_cast hn.ne'
  unfold credit cubic
  push_cast
  rw [show (t.choose 2:ℚ)=((t-1:Nat):ℚ)*t/2 by linarith only [two'],
    show (t.choose 3:ℚ)=((t-2:Nat):ℚ)*(((t-1:Nat):ℚ)*t)/6 by linarith only [three']]
  field_simp [pos]; ring1

theorem certified_power {t j H p s u v : Nat} (hpos : 0<H) (spos : 0<s)
    (zbound : j*s≤p*H) (vpos : 0<v) (guard : u<2*v)
    (amount : 24*v*H^3≤credit t j H*(2*v-u)) :
    4≤(2-(u:ℚ)/v)*(1+(p:ℚ)/s)^t := by
  have hp : (0:ℚ)<H := by exact_mod_cast hpos
  have sp : (0:ℚ)<s := by exact_mod_cast spos
  have vp : (0:ℚ)<v := by exact_mod_cast vpos
  have un : (u:ℚ)<2*v := by exact_mod_cast guard
  have eq : ((2*v-u:Nat):ℚ)=2*(v:ℚ)-u := by rw [Nat.cast_sub guard.le]; push_cast; rfl
  have h : 24*(v:ℚ)*(H:ℚ)^3≤(credit t j H:ℚ)*((2*v-u:Nat):ℚ) := by exact_mod_cast amount
  rw [eq,matches_credit _ _ _ hpos] at h
  have base : 4≤(2-(u:ℚ)/v)*cubic t ((j:ℚ)/H) := by
    have alt : 2-(u:ℚ)/v=(2*v-u)/v := by field_simp
    rw [alt,div_mul_eq_mul_div,le_div_iff₀ vp]
    apply le_of_mul_le_mul_left (a:=6*(H:ℚ)^3) _ (by positivity)
    linarith only [h]
  have arg : (j:ℚ)/H ≤ (p:ℚ)/s := (div_le_div_iff₀ hp sp).mpr (by exact_mod_cast zbound)
  have bound := (cubic_le_pow t ((j:ℚ)/H) (div_nonneg (Nat.cast_nonneg _) hp.le)).trans
    (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hp.le)) (add_le_add_left arg 1) t)
  apply base.trans
  apply mul_le_mul_of_nonneg_left bound
  exact sub_nonneg.mpr ((div_le_iff₀ vp).mpr un.le)

theorem terminal_room {d P j S X p s x t : Nat} (hd : 3≤d) (scale : d≤P)
    (sp : P*S≤s) (xp : x≤P*X) (jp : j*P≤p) (sd : s<(S+1)*P)
    (geometry : 2*X≤d*S) (gap : t+2≤x) :
    (∀a∈Carry.staticCap d (t+1),a≤s) ∧
    t+(Carry.staticCap d (t+1)).sum+exponent d S X≤s*(d-1) ∧ j*s≤p*(S+1) := by
  have eq : d*S-2*X+2*X=d*S := Nat.sub_add_cancel geometry
  let D:=d*S-2*X
  have diff : D+2*X=d*S := eq
  have s1 := Nat.mul_le_mul_left d sp
  have x1 := Nat.mul_le_mul_left 2 xp
  have v := Nat.mul_le_mul_left P geometry
  have x2 : x≤d*s := by nlinarith only [s1,x1,v]
  constructor
  · intro a ha
    exact (static_cap_ceiling (by omega) ha).trans ((ceilQ_le_iff (by omega)).mpr (by omega))
  constructor
  · have static := static_sum_bound (by omega : 2≤d) gap
    have bound := Nat.mul_le_mul_left (2*d-2) xp
    have pp := Nat.mul_le_mul_right D scale
    have lower := Nat.mul_le_mul_left (d-1) pp
    have sc := Nat.mul_le_mul_left (d*(d-1)) sp
    have equal := congrArg (fun u=>(d-1)*P*u) diff
    have d1 : d-1+1=d := by omega
    have d2 : 2*d-2=2*(d-1) := by omega
    rw [d2] at bound static
    have e : exponent d S X ≤ 2+(d-1)*D := by unfold exponent; dsimp only [D]; split <;> omega
    apply Nat.le_of_mul_le_mul_left (c:=d) _ (by omega)
    have ex := Nat.mul_le_mul_left d e
    nlinarith only [static,bound,lower,sc,equal,ex]
  · have a := Nat.mul_le_mul_left j sd.le
    have b := Nat.mul_le_mul_right (S+1) jp
    nlinarith only [a,b]

end Dary.Root.TermCredit
