import Dary.RootMultiscale
import Mathlib.Data.Nat.Factorial.Basic

namespace Dary.Root.Scale
open Loss

/-- A chain of h extra digits increases the bottom width by at least h. -/
private theorem linear_pow (d z h : Nat) (hd : 2≤d) (hz : 1≤z) :
    z+h ≤ d^h*z := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ']
    have p : 1≤d^h*z := (show 1≤z+h by omega).trans ih
    have b := Nat.mul_le_mul_right (d^h*z) hd
    rw [Nat.mul_assoc]
    omega

private theorem bottom_width {d i J h : Nat} (hd : 2≤d) (hj : 0<J)
    (e : i/d^(h+1)=J) : d*J+h≤i := by
  have z : 1≤d*J := Nat.mul_pos (by omega) hj
  have h1 := linear_pow d (d*J) h hd z
  have H := Nat.div_mul_le_self i (d^(h+1))
  rw [e,pow_succ] at H
  calc
    _ ≤ d^h*(d*J) := h1
    _ = J*(d^h*d) := by ring1
    _ ≤ i := H

private theorem geometric_budget {d B M i h : Nat} (hd : 2≤d) (hB : d≤B)
    (w : B+h≤i) (start : 32*d*M≤d^(B-d)) (hm : 1≤M) :
    16*d*M*2^h≤divisor d i := by
  have p : d^(B-d)*2^h ≤ d^(i-d) := by
    calc
      _ ≤ d^(B-d)*d^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd h)
      _ = d^(B-d+h) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have gt := Nat.mul_le_mul_right (2^h) start
  have v : 1≤2^h := Nat.one_le_pow _ _ (by decide)
  have lm : d≤16*d*M*2^h := by
    calc
      d ≤ 16*d := by omega
      _ ≤ 16*d*M := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (16*d) hm
      _ ≤ _ := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (16*d*M) v
  apply le_trans _ (le_max_right _ _ : d^(i-d)-d≤divisor d i)
  have hh : 2*(16*d*M*2^h)≤d^(i-d) := by
    calc
      _ = (32*d*M)*2^h := by ring1
      _ ≤ _ := gt.trans p
  omega

theorem compact_budget {d J h i : Nat} (hd : 3≤d) (hi : d≤11)
    (hJ : 24≤d*J) (e : i/d^(h+1)=J) :
    16*d*10000000*2^h≤divisor d i := by
  have hj : 0<J := by by_contra! hz; simp [show J=0 by omega] at hJ
  have w := bottom_width (by omega : 2≤d) hj e
  apply geometric_budget (B:=24) (by omega) (by omega) (by omega) _ (by decide)
  by_cases three : d=3
  · subst d; decide
  by_cases small : d≤7
  · have lo : 4^17≤d^(24-d) :=
      (Nat.pow_le_pow_left (by omega : 4≤d) 17).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  · have lo : 8^13≤d^(24-d) :=
      (Nat.pow_le_pow_left (by omega : 8≤d) 13).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega

private theorem large_factorial {d : Nat} (hd : 12≤d) : 16*d*500000 ≤ d.factorial := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    have mul := Nat.mul_le_mul_right (d+1) ih
    rw [Nat.factorial_succ]
    have e : (16*d*500000)*(d+1)≥16*(d+1)*500000 := by nlinarith
    exact e.trans (by simpa only [Nat.mul_comm _ (d+1)] using mul)

theorem outer_budget {d J h i : Nat} (hd : 12≤d) (hj : 1≤J) (e : i/d^(h+1)=J) :
    16*d*500000*2^h≤divisor d i := by
  obtain _|u := h
  · simpa only [Nat.pow_zero,Nat.mul_one] using
      (large_factorial hd).trans (le_max_left d.factorial (d^(i-d)-d))
  · have grow := linear_pow d (d*d*J) u (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hj)
    have floor := Nat.div_mul_le_self i (d^(u+1+1))
    rw [e,pow_succ,pow_succ] at floor
    have same : J*(d^u*d*d)=d^u*(d*d*J) := by ring1
    rw [same] at floor
    have room : 2*d+1+(u+1)≤i := by
      have h := Nat.mul_le_mul_left (d*d) hj
      simp only [Nat.mul_one] at h
      nlinarith [grow.trans floor]
    apply geometric_budget (B:=2*d+1) (by omega) (by omega) room _ (by decide)
    have large := large_factorial hd
    have ff := Nat.factorial_le_pow d
    rw [show 2*d+1-d=d+1 by omega,pow_succ]
    have c := Nat.mul_le_mul_left (d^d) (show 2≤d by omega)
    omega

/-- The multiplicative errors along all the rounded scales have a rational
upper bound. No analytic estimate for a logarithm is used. -/
theorem perturb_bound {d J M : Nat} (hM : 4≤M)
    (budget : ∀ h i, i/d^(h+1)=J → 16*d*M*2^h≤divisor d i)
    (h i : Nat) (idx : i/d^h=J) :
    perturb d h i ≤ 1+4/(M:ℚ)-(4/(M:ℚ))/(2:ℚ)^h := by
  induction h generalizing i with
  | zero => simp [perturb]
  | succ h ih =>
    have E := budget h i idx
    have eq : i/d/d^h=J := by rwa [Nat.div_div_eq_div_mul,←pow_succ']
    have prev := ih (i/d) eq
    have mp : 0<(M:ℚ) := by exact_mod_cast (show 0<M by omega)
    have p : 0<(2:ℚ)^h := by positivity
    have den : 0<(divisor d i:ℚ) := by exact_mod_cast divisor_pos d i
    have l : 0≤error d i := error_nonneg _ _
    have bound : error d i≤1/((M:ℚ)*2^h) := by
      unfold error
      rw [div_le_div_iff₀ den (mul_pos mp p),one_mul]
      have exactE : 16*(d:ℚ)*M*2^h≤divisor d i := by exact_mod_cast E
      linarith only [exactE]
    have small : 4/(M:ℚ)≤1 := (div_le_iff₀ mp).mpr (by simpa only [one_mul] using (show (4:ℚ)≤M by exact_mod_cast hM))
    have plus : 0≤(4/(M:ℚ))/(2:ℚ)^h := div_nonneg (div_nonneg (by decide) mp.le) p.le
    have upper : perturb d h (i/d)≤2 := by linarith only [prev,small,plus]
    have step := mul_le_mul_of_nonneg_left upper l
    have step' := mul_le_mul_of_nonneg_right bound (show (0:ℚ)≤2 by decide)
    have eq' : (4/(M:ℚ))/(2:ℚ)^h - (4/(M:ℚ))/(2:ℚ)^(h+1)=2/((M:ℚ)*2^h) := by
      rw [pow_succ]; field_simp; ring1
    change (1+error d i)*perturb d h (i/d)≤_
    have lin : 1/((M:ℚ)*2^h)*2=2/((M:ℚ)*2^h) := by ring1
    rw [lin] at step'
    linarith only [prev,step,step',eq']

theorem compact_error {d J h i : Nat} (hd : 3≤d) (hi : d≤11)
    (hJ : 24≤d*J) (idx : i/d^h=J) : (perturb d h i)^2 ≤ 1000001/1000000 := by
  have u := perturb_bound (M:=10000000) (by decide) (fun _ _=>compact_budget hd hi hJ) h i idx
  have v : 0≤ (4/(10000000:ℚ))/(2:ℚ)^h := div_nonneg (by norm_num) (pow_nonneg (by decide) _)
  have red : perturb d h i ≤ 1+4/(10000000:ℚ) := by linarith only [u,v]
  have hsq := pow_le_pow_left₀ (zero_le_one.trans (perturb_one_le d h i)) red 2
  exact hsq.trans (by norm_num)

theorem outer_error {d J h i : Nat} (hd : 12≤d) (hj : 1≤J)
    (idx : i/d^h=J) : (perturb d h i)^2≤10001/10000 := by
  have u := perturb_bound (M:=500000) (by decide) (fun _ _=>outer_budget hd hj) h i idx
  have v : 0≤ (4/(500000:ℚ))/(2:ℚ)^h := div_nonneg (by norm_num) (pow_nonneg (by decide) _)
  have red : perturb d h i ≤ 1+4/(500000:ℚ) := by linarith only [u,v]
  have hsq := pow_le_pow_left₀ (zero_le_one.trans (perturb_one_le d h i)) red 2
  exact hsq.trans (by norm_num)

end Dary.Root.Scale
