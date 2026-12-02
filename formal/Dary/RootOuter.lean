import Dary.RootAmplifiedTransfer
import Dary.CertOuterRoot
import Dary.CarryDenseTransfer
import Dary.LeafThirdBlock

namespace Dary.Root.Outer
open Profile Carry Geometry Scale

theorem budget_power {p s : Nat} (hp : 3≤p) (hs : p≤s) :
    4 ≤ (2-(197/100:ℚ))*(1+(p:ℚ)/s)^(4*s) := by
  have sp : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have pp : (3:ℚ)≤p := by exact_mod_cast hp
  have b := Power.bernoulli ((p:ℚ)/s) (div_nonneg (Nat.cast_nonneg _) sp.le) s
  have eq : (s:ℚ)*((p:ℚ)/s) = p := by field_simp
  rw [eq] at b
  have four : (4:ℚ)≤(1+(p:ℚ)/s)^s := by linarith only [pp,b]
  have pow := pow_le_pow_left₀ (show (0:ℚ)≤4 by norm_num) four 4
  rw [Nat.mul_comm 4 s,pow_mul]
  have h := mul_le_mul_of_nonneg_left pow (show 0≤2-(197/100:ℚ) by norm_num)
  exact (by norm_num : (4:ℚ)≤(2-197/100)*4^4).trans h

theorem numeric_outer {d k : Nat} (hd : 12≤d) (hk : 3*d<k)
    (prior : EarlierColumns d (by omega) k) : NumericAt d (by omega) k := by
  let p:=k/d
  have dp := Nat.div_mul_le_self k d
  have hp : 3≤p := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (by omega)
  have dpos : 0<d := by omega
  have hlt : p+1<k := by
    have hm := Nat.mul_le_mul_left p (show 3≤d by omega)
    dsimp [p] at *
    nlinarith only [hm,dp,hp]
  apply numeric_at_of_extreme_step (by omega) (by omega)
  intro s x mid len gap limits _ _
  by_cases quiet : s<p
  · exact Or.inl (FarRoot.vacant_dominated (by omega) (by omega) _ quiet)
  by_cases far : (d-1)*(p+1)*(s+p)+x≤(d-1)*p*x
  · exact FarRoot.far_step (by omega) (by omega) prior (by omega) hlt mid len
      (fun a h=>(limits a h).1) (by omega) gap far
  right
  have wgt : Dense.weight d=d := by simp [Dense.weight,show d≠3 by omega,max_eq_right (by omega : 6≤d)]
  by_cases dense : x≤Dense.capacity d p
  · apply Dense.transfer (by omega) prior hlt gap dense _ mid
    simp only [Dense.capacity,wgt] at dense
    have h : d*(p+1)+1<2*k := by
      have d3 := Nat.mul_le_mul_left d hp
      change p*d≤k at dp
      nlinarith only [dp,d3,hd]
    omega
  have nd : d*(p+1)≤2*x := by simp only [Dense.capacity,wgt] at dense; omega
  have near : (d-1)*p*x < (d-1)*(p+1)*(s+p)+x := by omega
  have reg := CertStarTilt.outer_size hd hp near nd
  have spread := CertStarTilt.outer_width hd hp prior hlt (show s≤x by omega) near nd
  have pred : x-1+1=x := by omega
  have cap : ∀t,s≤t → t<x-1 → ∀a∈staticCap d (t+1),a≤s := by
    intro t _ ty a ha
    apply (static_cap_ceiling (by omega) ha).trans
    apply (ceilQ_le_iff dpos).mpr
    have d2 := Nat.mul_le_mul_right s (show 2≤d by omega)
    omega
  have room : ∀t,s≤t → t<x-1 → t+(staticCap d (t+1)).sum+4*s≤s*(d-1) := by
    intro t _ ty
    have ub := static_sum_bound (by omega : 2≤d) (by omega : t+2≤x)
    have larger := Nat.mul_le_mul_right x (Nat.sub_le (2*d) 2)
    have ub' : t+(staticCap d (t+1)).sum+2≤2*x := by
      apply Nat.le_of_mul_le_mul_left _ dpos
      exact (ub.trans larger).trans (le_of_eq (by ring1))
    have m := Nat.mul_le_mul_left s (show 8≤d-1 by omega)
    omega
  have go := Telescope.amplified_transfer (y:=x-1) (by omega : 3≤d) prior mid len
    (by rw [pred]; exact limits) (by omega) (by omega) hlt (by omega)
    (197/100) (by norm_num) (by rw [pred]; exact spread) (4*s)
    (budget_power hp (by omega)) cap room
  simpa only [pred] using go

theorem source_outer_of_bounded (bounded : Triple.BoundedThird) {d k : Nat} (hd : 12≤d) (hk : 0<k) :
    ColumnExtremality d (by omega) (evenTree d k (by omega) hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases low : k≤3*d
    · exact Triple.finite_third_of_bounded bounded (by omega) hk low
    have prior : EarlierColumns d (by omega) k := fun j hj lt=>ih j lt hj
    exact column_of_evenJoins (by omega) hk prior (evenJoins_of_numericAt (by omega) (by omega)
      (numeric_outer hd (by omega) prior))

/-- Beyond the last possible third-block exception the source theorem uses
only the analytical root induction and the smaller determinant certificate. -/
theorem cofinite_source {d : Nat} (hd : 61≤d) : HostExtremality d (by omega) := by
  have below (k : Nat) (hk : 0<k) : ColumnExtremality d (by omega) (evenTree d k (by omega) hk) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases cherry : k≤2*d
      · exact Cherry.finite_cherry_extremality (by omega) hk cherry
      have prior : EarlierColumns d (by omega) k := fun j hj lt=>ih j lt hj
      apply column_of_evenJoins (by omega) hk prior
      apply evenJoins_of_numericAt (by omega) (by omega)
      by_cases base : k≤3*d
      · exact Triple.numeric_third_at (by omega) (fun _ _ _ bad=>False.elim (by omega)) (by omega) base prior
      · exact numeric_outer (by omega) (by omega) prior
  intro T valid k hk
  simpa only [sourceColumn_positive d (show 2≤d by omega) _ _ (positive_leaves valid)] using below k hk T valid

end Dary.Root.Outer
