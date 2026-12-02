import Dary.RootLoss
import Dary.RootZoom
import Dary.CarrySupport

namespace Dary.Root.Scale
open Profile Loss

def ceilQ (d n : Nat) : Nat := n/d + if n%d=0 then 0 else 1

theorem cap_bounds {d n a : Nat} (h : a ∈ capacities d n) : n/d≤a ∧ a≤ceilQ d n := by
  simp only [capacities,List.mem_append,List.mem_replicate] at h
  rcases h with ⟨_,rfl⟩|⟨nz,rfl⟩ <;> simp_all [ceilQ]

theorem ceilQ_le_iff {d n a : Nat} (hd : 0<d) : ceilQ d n≤a ↔ n≤d*a := by
  have rem := Nat.mod_lt n hd
  have eq := Nat.mod_add_div n d
  unfold ceilQ
  by_cases h : n%d=0
  · simp only [h,if_true,Nat.add_zero,Nat.zero_add] at eq ⊢
    exact ⟨fun hh => eq.symm.le.trans (Nat.mul_le_mul_left d hh),
      fun hh => Nat.le_of_mul_le_mul_left (eq.le.trans hh) hd⟩
  · simp only [h,if_false]
    constructor
    · intro hl
      have big := Nat.mul_le_mul_left d hl
      rw [Nat.mul_add,Nat.mul_one] at big
      omega
    · intro hl
      by_cases le : a≤n/d
      · have big := Nat.mul_le_mul_left d le
        omega
      · exact Nat.lt_of_not_ge le

theorem ceilQ_comp (d e n : Nat) (hd : 0<d) (he : 0<e) :
    ceilQ e (ceilQ d n)=ceilQ (d*e) n := by
  apply le_antisymm
  · apply (ceilQ_le_iff he).mpr
    apply (ceilQ_le_iff hd).mpr
    rw [←Nat.mul_assoc]
    exact (ceilQ_le_iff (Nat.mul_pos hd he)).mp le_rfl
  · apply (ceilQ_le_iff (Nat.mul_pos hd he)).mpr
    rw [Nat.mul_assoc]
    exact (ceilQ_le_iff hd).mp ((ceilQ_le_iff he).mp le_rfl)

def ordered (F : Nat → Nat → Nat) (j : Nat) : Prop :=
  ∀ a b, a≤b → F (j+1) a * F j b ≤ F (j+1) b * F j a

def widthRatio (F : Nat → Nat → Nat) (j n : Nat) : ℚ := (F (j+1) n : ℚ)/(F j n : ℚ)

def error (d i : Nat) : ℚ := (16*(d:ℚ))/(divisor d i:ℚ)

theorem divisor_pos (d i : Nat) : 0<divisor d i :=
  (Nat.factorial_pos _).trans_le (le_max_left _ _)

theorem error_nonneg (d i : Nat) : 0≤error d i := by
  unfold error
  exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem divisor_mono {d a b : Nat} (hd : 0<d) (h : a≤b) : divisor d a≤divisor d b :=
  max_le_max_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right hd (Nat.sub_le_sub_right h _)) _)

theorem error_mono {d a b : Nat} (hd : 0<d) (h : a≤b) : error d b≤error d a := by
  unfold error
  apply div_le_div_of_nonneg_left (by positivity)
  · exact_mod_cast divisor_pos d a
  · exact_mod_cast divisor_mono hd h

theorem full_range {d K j b : Nat} (hd : 3≤d) (hj : 1≤j) (hb : b≤d)
    (prior : EarlierColumns d (by omega) K) (hlt : j+1<K) (special : d=3 → 2≤j)
    (n : Nat) :
    let F := evenCount d (by omega)
    (cross F d j b n:ℚ) ≤ F (d*j+b) n ∧
      (F (d*j+b) n:ℚ) ≤ (1+error d (d*j+b))*(cross F d j b n:ℚ) := by
  let F := evenCount d (by omega)
  let i := d*j+b
  have within := within_to_cross (b:=b) hd hj hb prior hlt special n
  have rec := Carry.evenCount_digits (by omega : 2≤d) j b n hb (by
    have := Nat.mul_le_mul_left d hj; omega)
  change F i n = Loss.within F d i n + cross F d j b n at rec
  change (cross F d j b n:ℚ) ≤ F i n ∧ (F i n:ℚ) ≤ (1+error d i)*(cross F d j b n:ℚ)
  rw [rec,Nat.cast_add]
  constructor
  · have h : 0≤(Loss.within F d i n:ℚ) := by positivity
    linarith
  · have pos : (0:ℚ)<divisor d i := by exact_mod_cast divisor_pos d i
    have h : (divisor d i:ℚ)*(Loss.within F d i n:ℚ) ≤
        16*(d:ℚ)*(cross F d j b n:ℚ) := by exact_mod_cast within
    have hh : (Loss.within F d i n:ℚ)≤error d i*(cross F d j b n:ℚ) := by
      unfold error
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]
      linarith only [h]
    linarith only [hh]

theorem cross_digit (d n j c : Nat) (hd : 0<d) (F : Nat → Nat → Nat) (tp : ordered F j) :
    F (j+1) (n/d)*((d-c)*cross F d j c n) ≤ F j (n/d)*((c+1)*cross F d j (c+1) n) ∧
    F j (ceilQ d n)*((c+1)*cross F d j (c+1) n) ≤ F (j+1) (ceilQ d n)*((d-c)*cross F d j c n) := by
  let xs := (capacities d n).map (Carry.columnState F j)
  have h := Zoom.adjacent_sandwich xs c (F (j+1) (n/d)) (F j (n/d))
     (F (j+1) (ceilQ d n)) (F j (ceilQ d n)) (by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      simpa only [Carry.columnState,Nat.mul_comm] using tp _ a (cap_bounds ha).1)
     (by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      simpa only [Carry.columnState,Nat.mul_comm] using tp a _ (cap_bounds ha).2)
  simpa only [xs,List.length_map,capacities_length d n hd,cross] using h

theorem cross_positive {d n j c : Nat} (hd : 2≤d) (hc : c≤d) (h : j+1≤n/d) :
    0<cross (evenCount d hd) d j c n := by
  have low := (Carry.evenCount_positive_iff hd j (n/d)).mpr (by omega)
  have high := (Carry.evenCount_positive_iff hd (j+1) (n/d)).mpr h
  have choose := Nat.choose_pos hc
  have L := cross_lower hd j c n
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos choose (Nat.pow_pos low)) (Nat.pow_pos high)) L

/-- The discrete digit factor is shared by every host size. Both bounds
retain the exact normalized error at the parent width. -/
theorem digit_step {d K j c n : Nat} (hd : 3≤d) (hj : 1≤j) (hc : c<d)
    (prior : EarlierColumns d (by omega) K) (hlt : j+1<K) (special : d=3 → 2≤j)
    (tp : ordered (evenCount d (by omega)) j) (support : j+1≤n/d) :
    let F := evenCount d (by omega)
    let i := d*j+c
    let u := ((d-c:Nat):ℚ)/((c+1:Nat):ℚ)
    u*widthRatio F j (n/d) ≤ (1+error d i)*widthRatio F i n ∧
    widthRatio F i n ≤ (1+error d i)*u*widthRatio F j (ceilQ d n) := by
  let F := evenCount d (by omega)
  let i := d*j+c
  let A : ℚ := cross F d j c n
  let B : ℚ := cross F d j (c+1) n
  let v : ℚ := ((c+1:Nat):ℚ)
  let w : ℚ := (d-c:Nat)
  let E := 1+error d i
  have ap : 0<A := by dsimp only [A,B,F]; exact_mod_cast cross_positive (by omega : 2≤d) hc.le support
  have bp : 0<B := by dsimp only [A,B,F]; exact_mod_cast cross_positive (by omega : 2≤d) (by omega : c+1≤d) support
  have vp : 0<v := by dsimp [v]; positivity
  have ep : 0<E := by have := error_nonneg d i; dsimp [E]; linarith
  have bound := cross_digit d n j c (by omega) F tp
  have main := full_range hd hj hc.le prior hlt special n
  have more := full_range (b:=c+1) hd hj (by omega) prior hlt special n
  change (A≤(F i n:ℚ)) ∧ (F i n:ℚ)≤E*A at main
  change (B≤(F (i+1) n:ℚ)) ∧ (F (i+1) n:ℚ)≤(1+error d (i+1))*B at more
  have h0 : 0<(F i n:ℚ) := ap.trans_le main.1
  have hi : n/d ≤ ceilQ d n := Nat.le_add_right _ _
  have lpos : 0<(F j (n/d):ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) j (n/d)).mpr (by omega)
  have rpos : 0<(F j (ceilQ d n):ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) j (ceilQ d n)).mpr (by omega)
  have en : (1+error d (i+1))*B≤E*B := by
    apply mul_le_mul_of_nonneg_right _ bp.le
    exact add_le_add_left (error_mono (by omega : 0<d) (Nat.le_succ i)) _
  have hl : (F (j+1) (n/d):ℚ)*(w*A)≤(F j (n/d):ℚ)*(v*B) := by dsimp only [w,v,A,B]; exact_mod_cast bound.1
  have hr : (F j (ceilQ d n):ℚ)*(v*B)≤(F (j+1) (ceilQ d n):ℚ)*(w*A) := by dsimp only [w,v,A,B]; exact_mod_cast bound.2
  have lo : (w/v)*widthRatio F j (n/d)≤B/A := by
    unfold widthRatio
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos vp lpos) ap]
    linarith only [hl]
  have ri : B/A≤(w/v)*widthRatio F j (ceilQ d n) := by
    unfold widthRatio
    rw [div_mul_div_comm,div_le_div_iff₀ ap (mul_pos vp rpos)]
    linarith only [hr]
  change (w/v)*widthRatio F j (n/d) ≤ E*widthRatio F i n ∧
    widthRatio F i n≤E*(w/v)*widthRatio F j (ceilQ d n)
  constructor
  · apply lo.trans
    unfold widthRatio
    rw [←mul_div_assoc,div_le_div_iff₀ ap h0]
    exact (mul_le_mul_of_nonneg_left main.2 bp.le).trans (by
      have z := mul_le_mul_of_nonneg_right more.1 (mul_nonneg ep.le ap.le)
      linarith only [z])
  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ri ep.le)
    unfold widthRatio
    rw [←mul_div_assoc,div_le_div_iff₀ h0 ap]
    have v1 := mul_le_mul_of_nonneg_right (more.2.trans en) ap.le
    have v2 := mul_le_mul_of_nonneg_left main.1 (mul_nonneg ep.le bp.le)
    exact v1.trans (by linarith only [v2])

end Dary.Root.Scale
