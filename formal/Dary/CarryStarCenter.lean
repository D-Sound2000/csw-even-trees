import Dary.CarryStarCenterPay

namespace Dary.Carry
open Dary.Profile

theorem star_ordered_pay {d q u Z c e w A B : ℚ}
    (hd : 3≤d) (hq : 0≤q) (hu : 2≤u) (hZ : 0≤Z) (hc : 0≤c)
    (hw : 0≤w) (hA : 0≤A) (hB : 0≤B)
    (slope : d*q*c=u*Z) (curvature : (d-1)*q*w≤e) (clone : u*A≤q*B) :
    Z*w≤c*e ∧ (d+1)*A*w≤B*e := by
  have ur : d+1≤u*(d-1) := by
    nlinarith only [mul_nonneg (show 0≤u-2 by linarith) (show 0≤d-1 by linarith),hd]
  have den : 0<d := by linarith
  constructor
  · have a := mul_le_mul_of_nonneg_left curvature hc
    have b := mul_le_mul_of_nonneg_left a den.le
    have eq := congrArg (fun t : ℚ => (d-1)*w*t) slope
    dsimp at eq
    have h := mul_le_mul_of_nonneg_right (show d≤u*(d-1) by linarith only [ur]) (mul_nonneg hZ hw)
    apply le_of_mul_le_mul_left _ den
    linarith only [b,eq,h]
  · have a := mul_le_mul_of_nonneg_left curvature hB
    have b := mul_le_mul_of_nonneg_left clone (mul_nonneg (show 0≤d-1 by linarith) hw)
    have c := mul_le_mul_of_nonneg_right ur (mul_nonneg hA hw)
    linarith only [a,b,c]

theorem star_centered_det (d q : ℕ) (width : Bool → ℕ) (a : Bool → Window)
    (hd : 3≤d) (hu : ∀ i,2≤width i) (hA : ∀ i,0≤(a i).now)
    (hB : ∀ i,0≤(a i).back ∧ 0≤(a i).fwd ∧ 0≤(a i).second)
    (clone : ∀ i,(width i:ℚ)*(a i).now ≤ q*(a i).fwd)
    (curv : ∀ i,((d:ℚ)-1)*q*(a i).second≤starSlope d (width i) q) (k : Degree) :
    conv k (fun i=>(a i).back) (fun i=>(a i).fwd)+conv k (fun i=>(a i).now) (fun i=>(a i).second) ≤
      detCoeff k (fun i=>carryWindow d (a i) (starCross d (width i) q)) := by
  let Z := fun i=>starZ d (width i) q
  let c := fun i=>starSlope d (width i) q
  let w := fun i=>(a i).second
  have hz i : 0≤Z i := by dsimp [Z,starZ]; positivity
  have hc i : 0≤c i := by dsimp [c,starSlope]; positivity
  have pay (i j : Bool) := star_ordered_pay (by exact_mod_cast hd) (Nat.cast_nonneg q)
      (by exact_mod_cast hu i) (hz i) (hc i) (hB j).2.2 (hA i) (hB i).2.1
      (star_slope_inc d (width i) q (by omega) (by have := hu i; omega)) (curv j) (clone i)
  have P := pairs_mono k (fun i j => (pay i j).1)
  have Q := pairs_mono k (fun i j => (pay i j).2)
  have R := pairs_nonneg k (fun i j => mul_nonneg (hB i).1 (hc j))
  rw [centered_carry_expansion,detCoeff_centered]
  cases k <;> simp only [conv,pairs,starCross,Window.second,Window.fwd,Window.back,c,Z] at P Q R ⊢ <;>
    linarith only [P,Q,R]

theorem local_star_center {d K : ℕ} (hd₃ : 3≤d) (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (j n : ℕ) (hj : 2≤j) (jd : j<d) (hK : j+1<K) (old : LocalRegular d hd j (n+1)) :
    LocalRegular d hd j (d*(n+1)) := by
  let q:=n+1
  let a:=rowWindow d hd j q
  let width:=fun i : Bool => if i then j+1 else j
  have wu i : 2≤width i := by cases i <;> dsimp [width] <;> omega
  have wd i : width i≤d := by cases i <;> dsimp [width] <;> omega
  have wk i : width i<K := by cases i <;> dsimp [width] <;> omega
  have growth i := source_growth hd prior (by have := wu i; omega : 0<width i) (wk i) q
  have eq (i : Bool) : rowWindow d hd j (d*q) i =
      carryWindow d (a i) (starCross d (width i) q) := by
    have h := countWindow_carry hd 0 (width i) n (wd i) (by simpa using wu i)
    simpa only [Nat.mul_zero,zero_add,star_profile hd (by have := wu i; omega : 0<width i) n] using h
  have pos (i : Bool) : 0≤(a i).now := Nat.cast_nonneg _
  have nonneg (i : Bool) : 0≤(a i).back ∧ 0≤(a i).fwd ∧ 0≤(a i).second :=
    ⟨sub_nonneg.mpr (growth i).mono_back, sub_nonneg.mpr (growth i).mono_fwd,
      countWindow_second_nonneg hd (width i) q⟩
  have cap (i : Bool) : ((d:ℚ)-1)*q*(a i).second≤starSlope d (width i) q := by
    simpa only [q,Nat.cast_succ] using star_curvature_slope hd₃ (wu i) (wd i) n
  have det := star_centered_det d q width a hd₃ wu pos nonneg (fun i=>(growth i).clone_fwd) cap
  constructor
  · intro k
    change 0≤detCoeff k (rowWindow d hd j (d*q))
    rw [funext eq]
    exact le_trans (add_nonneg
      (pairs_nonneg k (fun i l=>mul_nonneg (nonneg i).1 (nonneg l).2.1))
      (pairs_nonneg k (fun i l=>mul_nonneg (pos i) (nonneg l).2.2))) (det k)
  · intro v hv
    let F:=evenCount d hd
    have prev := local_old hd (by omega : 0<j) old hv
    have H := carry_host_propagation (d-2) v a (fun i=>carryWindow d (a i) (starCross d (width i) q))
      _ pos (fun i=>(nonneg i).2.2) det prev
    change (countWindow d hd (d*j+v) (d*q)).second ≤
      weightedQuad (rationalMarks ((staticCap d (d*q)).map (rationalState F j))) v _
    rw [staticCap_digits (by omega : 0<d),List.map_replicate]
    simp only [rationalState]
    rw [show rationalMarks (List.replicate (d-2) ((F j q:ℚ),(F (j+1) q:ℚ))) =
      (fun r => crossing (d-2) r (F j q) (F (j+1) q)) from funext (fun r=>rationalMarks_replicate _ _ _ _)]
    rw [countWindow_second_carry hd j v n hv (by have := Nat.mul_le_mul_left d (show 1≤j by omega); omega)]
    rw [←funext eq,show d-2+1=d-1 by omega] at H
    exact H

end Dary.Carry
