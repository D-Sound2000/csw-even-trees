import Dary.RootGeometric
import Dary.RootPower

namespace Dary.Root.Loss
open Profile Geometric

def within (F : Nat → Nat → Nat) (d k n : Nat) : Nat := ((capacities d n).map (F k)).sum

def cross (F : Nat → Nat → Nat) (d p b n : Nat) : Nat :=
  marks ((capacities d n).map (Carry.columnState F p)) b

private theorem compare_hom (F : Nat → Nat → Nat) (d p b q u v : Nat)
    (low : u*F p (q+1)≤v*F p q) (high : u*F (p+1) (q+1)≤v*F (p+1) q) :
    u^d*homogeneous F d p b (q+1) ≤ v^d*homogeneous F d p b q := by
  have bound (r : Nat) := scale_marks u u (List.replicate d (F p (q+1),F (p+1) (q+1))) r
  have bound' (r : Nat) := scale_marks v v (List.replicate d (F p q,F (p+1) q)) r
  by_cases big : d<b
  · simp [homogeneous,Nat.choose_eq_zero_of_lt big]
  have e : d-b+b=d := by omega
  have compare := Root.Factorial.power_mono d (scale u u (F p (q+1),F (p+1) (q+1)))
      (scale v v (F p q,F (p+1) q)) ⟨low,high⟩ [] b
  have hu := bound b
  have hv := bound' b
  simp only [List.length_replicate,←Nat.pow_add,e,List.map_replicate,marks_replicate] at hu hv
  simp only [List.append_nil] at compare
  simpa only [←hu,←hv,homogeneous] using compare

private theorem capacities_bounds {d n a : Nat} (h : a ∈ capacities d n) :
    n/d ≤ a ∧ a ≤ n/d+1 := by
  simp only [capacities,List.mem_append,List.mem_replicate] at h
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

theorem cross_lower {d : Nat} (hd : 2≤d) (p b n : Nat) :
    homogeneous (evenCount d hd) d p b (n/d) ≤ cross (evenCount d hd) d p b n := by
  let C := evenCount d hd
  let base := Carry.columnState C p (n/d)
  let xs := capacities d n
  have order (ys : List Nat) (small : ∀ a ∈ ys, n/d≤a) :
      (List.replicate ys.length base).Forall₂ (fun x y : Nat×Nat => x.1≤y.1 ∧ x.2≤y.2)
        (ys.map (Carry.columnState C p)) := by
    induction ys with
    | nil => exact .nil
    | cons a ys ih =>
      rw [List.length_cons,List.replicate_succ,List.map_cons]
      have h := small a (by simp)
      exact .cons ⟨Carry.evenCount_mono hd _ h, Carry.evenCount_mono hd _ h⟩
        (ih (fun a ha => small a (by simp [ha])))
  have H := marks_monotone (order xs (fun _ h=> (capacities_bounds h).1)) b
  simpa only [xs,base,Carry.columnState,capacities_length _ _ (by omega : 0<d),marks_replicate,
    cross,homogeneous,C] using H

private theorem within_upper {d : Nat} (hd : 2≤d) (k n : Nat) :
    within (evenCount d hd) d k n ≤ d*evenCount d hd k (n/d+1) := by
  have H := mass_le_nat (capacities d n) (evenCount d hd k) (fun _ => evenCount d hd k (n/d+1))
    (fun _ h => Carry.evenCount_mono hd _ (capacities_bounds h).2)
  simpa only [within,mass_const_nat,capacities_length _ _ (by omega : 0<d)] using H

private theorem adjusted_delete {d k i q : Nat} (hd : 2≤d)
    (prior : EarlierColumns d hd k) (ipos : 0<i) (ilt : i<k)
    (iq : i≤q+1) (ratio : d*i≤2*(q+1)) :
    (d-2)*evenCount d hd i (q+1)≤d*evenCount d hd i q := by
  have del := FarRoot.delete_prior hd prior ipos ilt (show 0<q+1 by omega)
  simp only [Nat.add_one_sub_one] at del
  have e : (q+1-i)+i=q+1 := by omega
  have ed : (d-2)+2=d := by omega
  have a : d*(q+1-i)+d*i=d*(q+1) := by rw [←Nat.mul_add,e]
  have v : (d-2)*(q+1)+2*(q+1)=d*(q+1) := by rw [←Nat.add_mul,ed]
  have mul := Nat.mul_le_mul_right (evenCount d hd i (q+1))
    (show (d-2)*(q+1)≤d*(q+1-i) by omega)
  have h := mul.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d del)
  apply Nat.le_of_mul_le_mul_left (c:=q+1) _ (by omega)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

private theorem half_delete {d k i q : Nat} (hd : 2≤d) (prior : EarlierColumns d hd k)
    (ipos : 0<i) (ilt : i<k) (small : 2*i≤q+1) :
    evenCount d hd i (q+1) ≤ 2*evenCount d hd i q := by
  have del := FarRoot.delete_prior hd prior ipos ilt (show 0<q+1 by omega)
  simp only [Nat.add_one_sub_one] at del
  have h := (Nat.mul_le_mul_right (evenCount d hd i (q+1))
      (show q+1≤2*(q+1-i) by omega)).trans
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 del)
  apply Nat.le_of_mul_le_mul_left (c:=q+1) _ (by omega)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- On positive within support, deletion on the adjacent child widths costs
at most the factor 16 uniformly; the ternary p=1 corner is handled by its
separate finite base. -/
theorem homogeneous_next {d k p b q : Nat} (hd : 3≤d) (hp : 1≤p)
    (prior : EarlierColumns d (by omega) k) (hlt : p+1<k) (hq : d*p≤q+1)
    (exception : d=3 → 2≤p) :
    homogeneous (evenCount d (by omega)) d p b (q+1) ≤ 16*homogeneous (evenCount d (by omega)) d p b q := by
  let C := evenCount d (by omega)
  by_cases h3 : d=3
  · subst d
    have hbase := exception rfl
    have low := half_delete (by decide : 2≤3) prior hp (by omega : p<k) (by omega : 2*p≤q+1)
    have high := half_delete (by decide : 2≤3) prior (by omega : 0<p+1) hlt (by omega : 2*(p+1)≤q+1)
    have cmp := compare_hom C 3 p b q 1 2 (by simpa using low) (by simpa using high)
    change homogeneous C 3 p b (q+1) ≤ 16*homogeneous C 3 p b q
    have e : (2:Nat)^3=8 := by decide
    simp only [one_pow,Nat.one_mul,e] at cmp
    omega
  · have d4 : 4≤d := by omega
    have each {i : Nat} (ipos : 0<i) (hi : i≤p+1) :
        (d-2)*C i (q+1)≤d*C i q := by
      have ip : i≤2*p := by omega
      have a := Nat.mul_le_mul_left d ip
      have e : d*(2*p)=2*(d*p) := by ring1
      have qi : i≤q+1 := by have := Nat.mul_le_mul_right p (show 2≤d by omega); omega
      exact adjusted_delete (by omega) prior ipos (by omega) qi (by omega)
    have growth := compare_hom C d p b q (d-2) d (each hp (by omega)) (each (by omega) le_rfl)
    have fact : d^d≤16*(d-2)^d := by
      have h := Power.deletion_power d4
      have eq : ((d-2:Nat):ℚ)=(d:ℚ)-2 := by
        rw [Nat.cast_sub (by omega : 2≤d)]; norm_num
      rw [←eq] at h
      exact_mod_cast h
    have H := growth.trans (Nat.mul_le_mul_right (homogeneous C d p b q) fact)
    apply Nat.le_of_mul_le_mul_left (c:=(d-2)^d) _ (Nat.pow_pos (by omega : 0<d-2))
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using H

def divisor (d k : Nat) := max d.factorial (d^(k-d)-d)

/-- Integer form of within/cross ≤ 16 d / divisor, on all hosts and digits. -/
theorem within_to_cross {d k p b : Nat} (hd : 3≤d) (hp : 1≤p) (hb : b≤d)
    (prior : EarlierColumns d (by omega) k) (hlt : p+1<k)
    (exception : d=3 → 2≤p) (n : Nat) :
    divisor d (d*p+b)*within (evenCount d (by omega)) d (d*p+b) n ≤
      (16*d)*cross (evenCount d (by omega)) d p b n := by
  let C := evenCount d (by omega)
  let j := d*p+b
  let D := divisor d j
  let q := n/d
  have h := within_upper (by omega : 2≤d) j n
  have W : within C d j n ≤ d*C j (q+1) := h
  change D*within C d j n ≤ (16*d)*cross C d p b n
  by_cases unsupported : q+1<j
  · have empty := evenCount_past d (by omega : 2≤d) unsupported
    change C j (q+1)=0 at empty
    rw [empty,Nat.mul_zero] at W
    simp [Nat.eq_zero_of_le_zero W]
  have gg := factorial_or_geometric (by omega : 2≤d) hp hb
    (prior p hp (by omega)) (prior (p+1) (by omega) hlt) (q+1)
  have R : D*C j (q+1) ≤ homogeneous C d p b (q+1) := gg
  have idx : d*p≤q+1 := by dsimp only [j] at unsupported; omega
  have g := homogeneous_next (b:=b) hd hp prior hlt idx exception
  have X := cross_lower (by omega : 2≤d) p b n
  calc
    D*within C d j n ≤ D*(d*C j (q+1)) := Nat.mul_le_mul_left _ W
    _ = d*(D*C j (q+1)) := by ring1
    _ ≤ d*homogeneous C d p b (q+1) := Nat.mul_le_mul_left _ R
    _ ≤ d*(16*homogeneous C d p b q) := Nat.mul_le_mul_left _ g
    _ = (16*d)*homogeneous C d p b q := by ring1
    _ ≤ _ := Nat.mul_le_mul_left _ X

end Dary.Root.Loss
