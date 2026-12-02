import Dary.CarryDenseBase
import Dary.CarryDenseTernary

namespace Dary.Carry.Dense
open Profile

def weight (d : ℕ) := if d=3 then 5 else max 6 d

def capacity (d j : ℕ) := (weight d*(j+1)+1)/2

theorem capacity_iff {d j x : ℕ} : x≤capacity d j ↔ 2*x≤weight d*(j+1)+1 := by
  unfold capacity
  omega

theorem exchange_empty {d : ℕ} (hd : 2≤d) {s x : ℕ} (sep : s+2≤x) :
    exchangeCell (evenCount d hd) 0 s x := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le sep
  subst x
  simp only [exchangeCell,evenCount_empty,evenCount_one,Nat.one_mul,Nat.mul_one,Nat.add_sub_cancel,Nat.zero_add]
  have pr : s+2+v-1=s+1+v := by omega
  rw [pr]
  exact ⟨le_rfl,by omega,by nlinarith⟩

theorem exchange_one {d K s x : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hK : 2<K) (sep : s+2≤x) : exchangeCell (evenCount d (by omega)) 1 s x := by
  obtain ⟨low,high⟩ := scalar_exchanges (j:=1) (y:=x-1) hd prior (by decide) hK (by omega : s≤x-1)
  rw [show x-1+1=x by omega] at low high
  refine ⟨low,?_,high⟩
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le sep
  subst x
  rw [show s+2+v-1=s+1+v by omega]
  simp only [evenCount_one]
  change s*evenCount d _ 2 (s+2+v)+evenCount d _ 2 s*(s+2+v)≤
    (s+1)*evenCount d _ 2 (s+1+v)+evenCount d _ 2 (s+1)*(s+1+v)
  have H : (s:ℚ)*(evenCount d (by omega) 2 (s+2+v):ℚ)+(evenCount d (by omega) 2 s:ℚ)*(s+2+v)≤
      (s+1)*(evenCount d (by omega) 2 (s+1+v):ℚ)+(evenCount d (by omega) 2 (s+1):ℚ)*(s+1+v) := by
    simp only [pair_eq,pairCount,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have hs : (0:ℚ)≤s := Nat.cast_nonneg _
    have hv : (0:ℚ)≤v := Nat.cast_nonneg _
    nlinarith only [mul_nonneg hs hv,hs,hv,sq_nonneg (v:ℚ)]
  exact_mod_cast H

theorem capacity_children {d j y : ℕ} (hd : 0<d) (c : y+1≤capacity d j) :
    y/d+1≤capacity d (j/d) := by
  apply capacity_iff.mpr
  have C:=capacity_iff.mp c
  have rd:=Nat.mod_lt j hd
  have je:=Nat.mod_add_div j d
  have je' : j+1≤d*(j/d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have le:=Nat.mul_le_mul_left (weight d) je'
  rw [←Nat.mul_assoc,Nat.mul_comm (weight d) d,Nat.mul_assoc] at le
  have yo := Nat.div_mul_le_self y d
  by_contra bad
  have large : weight d*(j/d+1)≤2*(y/d) := by omega
  have h:=Nat.mul_le_mul_left d large
  rw [show d*(2*(y/d))=2*((y/d)*d) by ring1] at h
  omega

theorem generic_pure {d j s x : ℕ} (hd : 3≤d) (hj : 3≤j)
    (tern : d=3 → 11≤j) (four : d=4 → 7≤j) (five : d=5 → 4≤j)
    (cap : x≤capacity d j) : x≤d*(j-1) := by
  have c:=capacity_iff.mp cap
  by_cases d3 : d=3
  · subst d; simp [weight] at c; have :=tern rfl; omega
  by_cases d4 : d=4
  · subst d; simp [weight] at c; have :=four rfl; omega
  by_cases d5 : d=5
  · subst d; simp [weight] at c; have :=five rfl; omega
  have six : 6≤d := by omega
  rw [weight,if_neg d3,max_eq_right six] at c
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 3+h-1=2+h by omega,show 3+h+1=4+h by omega] at *
  rw [Nat.mul_add] at c ⊢
  have dh : 0≤d*h := Nat.zero_le _
  omega

/-- Strong coefficientwise exchange throughout the dense capacities, with the
wider ternary, quaternary and quinary bounds used by the outer rules. -/
theorem below {d K : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (j : ℕ) (small : j+1<K) (s x : ℕ) (sep : s+2≤x) (bound : x≤capacity d j) :
    exchangeCell (evenCount d (by omega)) j s x := by
  induction j using Nat.strong_induction_on generalizing s x with
  | h j ih =>
    by_cases zero : j=0
    · subst j; exact exchange_empty (by omega) sep
    by_cases one : j=1
    · subst j; exact exchange_one hd prior small sep
    by_cases tern : d=3 ∧ j≤10
    · obtain ⟨rfl,hj⟩ := tern
      exact ternary_seed (by omega) hj sep bound
    by_cases four : d=4 ∧ j≤6
    · obtain ⟨rfl,hj⟩ := four
      have b:=capacity_iff.mp bound
      have eq : weight 4=6 := by decide
      rw [eq] at b
      exact (denseSeed_sound (by decide) dense_four j s (by omega) hj (by omega)).2 x sep (by omega)
    by_cases five : d=5 ∧ j≤3
    · obtain ⟨rfl,hj⟩ := five
      have b:=capacity_iff.mp bound
      have eq : weight 5=6 := by decide
      rw [eq] at b
      exact (denseSeed_sound (by decide) dense_five j s (by omega) hj (by omega)).2 x sep (by omega)
    by_cases two : j=2
    · subst j
      have six : 6≤d := by omega
      have c:=capacity_iff.mp bound
      rw [weight,if_neg (by omega),max_eq_right six] at c
      exact exchange_two hd prior small sep (by simpa only [Nat.mul_comm] using c)
    let y:=x-1
    have yx : y+1=x := by dsimp [y]; omega
    have room := generic_pure (s:=s) hd (by omega : 3≤j) (by omega) (by omega) (by omega) bound
    have hroom : y/d<j-1 := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).2 (by rw [Nat.mul_comm]; omega)
    have rec := capacity_children (d:=d) (j:=j) (y:=y) (by omega) (yx.symm ▸ bound)
    have jd := (Nat.mod_add_div j d).symm
    rw [Nat.add_comm] at jd
    have lt : j/d<j := Nat.div_lt_self (by omega) (by omega)
    have R:=pure_lift (p:=j/d) (r:=j%d) (s:=s) (y:=y) hd prior (Nat.mod_lt _ (by omega))
      (by omega) (by omega) (by omega) (by omega) (fun h=>ih _ lt (by omega) _ _ (by omega) rec)
    rwa [←jd,yx] at R

end Dary.Carry.Dense
