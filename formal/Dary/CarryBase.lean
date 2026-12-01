import Dary.CarryNonstarCenter
import Dary.LeafIncrement

namespace Dary.Carry
open Dary.Profile

theorem cast_choose_pair (n : ℕ) : 2*(n.choose 2:ℚ)=(n:ℚ)*(n-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show (n+1).choose 2=n.choose 1+n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    push_cast
    linarith only [ih]

theorem base_back {d : ℕ} (hd : 2≤d) (n : ℕ) (i : Bool) :
    (rowWindow d hd 1 (n+1) i).back = if i then (n:ℚ) else 1 := by
  cases i
  · simp [rowWindow,countWindow,Window.back]
  · simp only [rowWindow,if_true,show 1+1=2 by decide,countWindow_back,increment_two]

theorem base_fwd {d : ℕ} (hd : 2≤d) (n : ℕ) (i : Bool) :
    (rowWindow d hd 1 n i).fwd = if i then (n:ℚ) else 1 := by
  cases i
  · simp [rowWindow,countWindow,Window.fwd]
  · simp only [rowWindow,if_true,show 1+1=2 by decide,countWindow_fwd,increment_two]

theorem base_curvature {d : ℕ} (hd : 2≤d) (n : ℕ) (i : Bool) :
    (rowWindow d hd 1 (n+1) i).second = if i then (1:ℚ) else 0 := by
  rw [Window.second,base_back,base_fwd]
  cases i <;> simp

theorem base_determinant {d : ℕ} (hd : 2≤d) (n : ℕ) (k : Degree) :
    detCoeff k (rowWindow d hd 1 (n+1)) =
    (match k with | .zero=>1 | .one=>(n:ℚ) | .two=>((n+1).choose 2:ℚ)) := by
  rw [detCoeff_centered]
  simp only [base_back,base_fwd,base_curvature]
  have h := cast_choose_pair (n+1)
  push_cast at h
  cases k <;> simp [conv,pairs,rowWindow,countWindow,evenCount_pair,Window.fwd,Window.back] <;>
    linarith only [h]

theorem base_det_nonneg {d : ℕ} (hd : 2≤d) (n : ℕ) (hn : 0<n) (k : Degree) :
    0≤detCoeff k (rowWindow d hd 1 n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [base_determinant]
  cases k <;> positivity

theorem base_noncarry {d : ℕ} (hd : 2≤d) (a b q : ℕ) (he : d=a+b+2) :
    LocalRegular d hd 1 (d*q+(b+1)) := by
  let B := fun i : Bool => if i then (q:ℚ) else 1
  have dp := Nat.mul_le_mul_right q hd
  have hm : 2*q≤d*q+b := by omega
  let m := d*q+b
  have bound : (2:ℚ)*q≤m := by exact_mod_cast hm
  have hq : (0:ℚ)≤q := Nat.cast_nonneg _
  have hs : (0:ℚ)≤m := Nat.cast_nonneg _
  have prod := mul_nonneg (sub_nonneg.mpr bound) (show 0≤(m:ℚ)+2*q by linarith)
  apply noncarry_local_of_payment hd he (by decide : 1≤1) B
      (fun i => by cases i <;> dsimp [B] <;> positivity) _ (fun i=>(base_fwd hd q i).symm)
  intro k
  rw [show d*q+(b+1)=m+1 by dsimp [m]; omega,base_determinant]
  have h := cast_choose_pair (m+1)
  push_cast at h
  cases k <;> dsimp [conv,pairs,B] <;> nlinarith only [h,hq,hs,bound,prod,sq_nonneg (q:ℚ)]

/-- The old determinant plus the crossing second difference fits under the
explicit base determinant at the next carry. -/
theorem base_center_room {d : ℕ} (hd : 2≤d) (n : ℕ) (k : Degree) :
    let a:=rowWindow d hd 1 (n+1)
    detCoeff k a + conv k (fun i=>(a i).now) (fun i=>(a i).second) ≤
      detCoeff k (rowWindow d hd 1 (d*(n+1))) := by
  let q:=n+1
  have hmul := Nat.mul_le_mul_right q hd
  have hq : (1:ℚ)≤q := by exact_mod_cast (show 1≤q by dsimp [q]; omega)
  have hm : (2:ℚ)*q≤(d*q:ℕ) := by exact_mod_cast hmul
  have dm : 0<d*q := by dsimp [q]; positivity
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dm)
  have tm : (t:ℚ)+1=(d*q:ℕ) := by exact_mod_cast ht.symm
  have sq := mul_nonneg (sub_nonneg.mpr hm)
    (show 0≤((d*q:ℕ):ℚ)+2*q-1 by linarith)
  dsimp only
  change _ ≤ detCoeff k (rowWindow d hd 1 (d*q))
  rw [ht,base_determinant,base_determinant]
  simp only [base_curvature]
  have h₁ := cast_choose_pair q
  have h₂ := cast_choose_pair (t+1)
  change 2*((n+1).choose 2:ℚ)=(q:ℚ)*(q-1) at h₁
  have castq : (q:ℚ)=n+1 := Nat.cast_succ n
  cases k <;> simp [conv,pairs,rowWindow,countWindow,evenCount_pair] <;>
    push_cast at h₂ <;> nlinarith only [tm,sq,h₁,h₂,hq,hm,castq,sq_nonneg (q:ℚ)]

theorem base_center {d : ℕ} (hd : 2≤d) (n : ℕ) (old : LocalRegular d hd 1 (n+1)) :
    LocalRegular d hd 1 (d*(n+1)) := by
  let q:=n+1
  let A:=rowWindow d hd 1 q
  let W:=fun i=>(A i).second
  let G:=fun j=>crossing (d-2) j (A false).now (A true).now
  have gpos j : 0≤G j := crossing_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · exact base_det_nonneg hd _ (Nat.mul_pos (by omega) (by omega))
  · intro c hc
    have h := weightedQuad_mono G gpos c (base_center_room hd n)
    rw [weightedQuad_add] at h
    have pro := projected_linear_product (d-2) c (fun i=>(A i).now) W
    have prev := local_old hd (by decide : 0<1) old hc
    change _ ≤ weightedQuad G c _ at prev
    change weightedQuad G c (fun k=>conv k (fun i=>(A i).now) W)=_ at pro
    rw [pro] at h
    change (countWindow d hd (d*1+c) (d*q)).second ≤
      weightedQuad (rationalMarks ((staticCap d (d*q)).map (rationalState (evenCount d hd) 1))) c _
    rw [staticCap_digits (by omega),List.map_replicate]
    change _ ≤ weightedQuad (rationalMarks (List.replicate (d-2) ((A false).now,(A true).now))) c _
    rw [show rationalMarks (List.replicate (d-2) ((A false).now,(A true).now))=G from
      funext fun r=>rationalMarks_replicate _ _ _ _]
    rw [countWindow_second_carry hd 1 c n hc (by omega)]
    rw [show d-1=d-2+1 by omega]
    exact le_trans (add_le_add_right prev _) h

/-- Unique representation of every positive host as a carry or a noncarry
with the two counts of static branches exposed. -/
theorem host_cases {d : ℕ} (hd : 2≤d) (m : ℕ) (hm : 0<m) :
    (∃ n, m=d*(n+1) ∧ n+1<m) ∨
    ∃ a b q, d=a+b+2 ∧ m=d*q+(b+1) := by
  have h := Nat.mod_add_div m d
  have r := Nat.mod_lt m (by omega : 0<d)
  by_cases z : m%d=0
  · left
    have eq : m=d*(m/d) := by omega
    have pos : 0<m/d := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.mul_zero] at eq
      omega
    exact ⟨m/d-1,by rwa [Nat.sub_add_cancel pos],by rw [Nat.sub_add_cancel pos]; exact Nat.div_lt_self hm (by omega)⟩
  · right
    exact ⟨d-1-m%d,m%d-1,m/d,by omega,by omega⟩

theorem local_one {d : ℕ} (hd : 2≤d) (m : ℕ) (hm : 0<m) : LocalRegular d hd 1 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases host_cases hd m hm with ⟨n,rfl,hs⟩ | ⟨a,b,q,he,rfl⟩
    · exact base_center hd n (ih _ hs (by omega))
    · exact base_noncarry hd a b q he

end Dary.Carry
