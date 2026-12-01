import Dary.CarryBase
import Dary.LeafStar

namespace Dary.Carry
open Dary.Profile

def starZ (d u q : ℕ) : ℚ := (d.choose u:ℚ)*(q:ℚ)^u
def starSlope (d u q : ℕ) : ℚ := ((d-1).choose (u-1):ℚ)*(q:ℚ)^(u-1)
def starCross (d u q : ℕ) : Window :=
  ⟨starZ d u q-starSlope d u q, starZ d u q,starZ d u q+starSlope d u q⟩

theorem star_slope_inc (d u q : ℕ) (hd : 0<d) (hu : 0<u) :
    (d:ℚ)*q*starSlope d u q=(u:ℚ)*starZ d u q := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨U,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  have H : ((D+1:ℕ):ℚ)*D.choose U = ((D+1).choose (U+1):ℚ)*(U+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq D U
  simp only [starZ,starSlope,Nat.add_one_sub_one,Nat.cast_succ,pow_succ] at H ⊢
  linarith only [congrArg (fun t : ℚ => t*(q:ℚ)^U*q) H]

theorem star_profile {d u : ℕ} (hd : 2≤d) (hu : 0<u) (n : ℕ) :
    profWindow d u (countWindow d hd 0 (n+1)) (countWindow d hd 1 (n+1)) =
      starCross d u (n+1) := by
  obtain ⟨D,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  subst d
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  let C : ℚ := (D.choose v:ℚ)*(n+1:ℚ)^v
  have Z : crossing (D+1) (v+1) 1 (n+1:ℚ)=starZ (D+1) (v+1) (n+1) := by
    simp [crossing,starZ]
  have inc : crossingIncrement (D+1) (v+1) 1 ((n:ℚ)+1) 0 1 = C := by
    rw [crossingIncrement_eq_oneSlot]
    simp [oneSlot,C]
  have e : C=starSlope (D+1) (v+1) (n+1) := by simp [C,starSlope]
  simp [profWindow,countWindow,Window.fwd,Window.back,starCross,Z,inc,e]

private theorem exponent_room (v : ℕ) : v+1≤2^v := by
  induction v with
  | zero => decide
  | succ v ih => rw [Nat.pow_succ]; omega

theorem star_curvature_slope {d u : ℕ} (hd : 3≤d) (hu : 2≤u) (hdu : u≤d) (n : ℕ) :
    ((d:ℚ)-1)*(n+1)*(countWindow d (by omega) u (n+1)).second ≤ starSlope d u (n+1) := by
  obtain ⟨v,he⟩ := Nat.exists_eq_add_of_le hu
  have eq : u=v+2 := by omega
  clear he
  subst u
  let s := (n+1)/2
  have hdiv := Nat.mod_add_div (n+1) 2
  have hr := Nat.mod_lt (n+1) (by decide : 0<2)
  have hq : 2*s≤n+1 := by dsimp [s]; omega
  have hds : n≤d*s := by
    have two := Nat.mul_le_mul_right s (show 2≤d by omega)
    dsimp [s] at *
    omega
  have curv := Root.Star.star_curvature hd hdu s n hds
  have sw : (countWindow d (by omega) (v+2) (n+1)).second ≤ ((d-2).choose v*s^v:ℕ) := by
    rw [Window.second,countWindow_fwd,countWindow_back]
    have H : ((increment (evenCount d (by omega)) (v+2) (n+1):ℕ):ℚ) ≤
      increment (evenCount d (by omega)) (v+2) n + ((d-2).choose v*s^v:ℕ) := by exact_mod_cast curv
    linarith only [H]
  have e : (d-2)+1=d-1 := by omega
  have choose := Nat.succ_mul_choose_eq (d-2) v
  change (d-2+1)*(d-2).choose v = (d-2+1).choose (v+1)*(v+1) at choose
  rw [e] at choose
  have power := exponent_room v
  have pow_bound : (v+1)*s^v≤(n+1)^v := by
    calc
      (v+1)*s^v ≤ 2^v*s^v := Nat.mul_le_mul_right _ power
      _ = (2*s)^v := (Nat.mul_pow ..).symm
      _ ≤ (n+1)^v := Nat.pow_le_pow_left hq _
  have room : (d-1)*(n+1)*((d-2).choose v*s^v) ≤ (d-1).choose (v+1)*(n+1)^(v+1) := by
    calc
      (d-1)*(n+1)*((d-2).choose v*s^v) = ((d-1)*(d-2).choose v)*(n+1)*s^v := by ring1
      _ = (d-1).choose (v+1)*(n+1)*((v+1)*s^v) := by rw [choose]; ring1
      _ ≤ (d-1).choose (v+1)*(n+1)*(n+1)^v := Nat.mul_le_mul_left _ pow_bound
      _ = _ := by rw [Nat.pow_succ]; ring1
  have factor : 0≤((d:ℚ)-1)*(n+1) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1≤d by omega))) (by positivity)
  have mul := mul_le_mul_of_nonneg_left sw factor
  apply mul.trans
  simp only [starSlope,show v+2-1=v+1 by omega]
  have bound := (show (((d-1)*(n+1)*((d-2).choose v*s^v):ℕ):ℚ) ≤
    (((d-1).choose (v+1)*(n+1)^(v+1):ℕ):ℚ) by exact_mod_cast room)
  push_cast [Nat.cast_sub (by omega : 1≤d)] at bound ⊢
  exact bound

end Dary.Carry
