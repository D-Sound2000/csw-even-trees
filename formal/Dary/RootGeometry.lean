import Dary.CarryStatic
import Dary.RootScale

namespace Dary.Root.Geometry
open Carry

theorem static_sum (d n : Nat) (hd : 2≤d) :
    (staticCap d n).sum = (d-2)*(n/d)+(n%d-1) := by
  by_cases h : n%d=0
  · simp [staticCap,h,sum_replicate_nat]
  · have r := Nat.mod_lt n (show 0<d by omega)
    rw [staticCap,if_neg h,sum_append_nat,sum_replicate_nat,sum_replicate_nat,Nat.mul_add,Nat.mul_one]
    have eq : d-1-n%d+(n%d-1)=d-2 := by omega
    have e := congrArg (fun z=>z*(n/d)) eq
    simp only [Nat.add_mul] at e
    omega

/-- The two distinguished subcapacities are excluded. This bound includes
the transition from a full last residue to an all-equal child vector. -/
theorem static_sum_bound {d t x : Nat} (hd : 2≤d) (gap : t+2≤x) :
    d*(t+(staticCap d (t+1)).sum+2) ≤ (2*d-2)*x := by
  apply le_trans _ (Nat.mul_le_mul_left (2*d-2) gap)
  let q := (t+1)/d
  let r := (t+1)%d
  have eq : d*q+r=t+1 := by dsimp [q,r]; have := Nat.mod_add_div (t+1) d; omega
  have lt : r<d := Nat.mod_lt _ (by omega)
  have hd' : d-2+2=d := by omega
  have de : 2*d-2=(d-2)+d := by omega
  rw [static_sum d _ hd,de]
  change d*(t+((d-2)*q+(r-1))+2)≤(d-2+d)*(t+2)
  have t2 : t+2=d*q+r+1 := by omega
  have sub : (d-2)*q+2*q=d*q := by rw [←Nat.add_mul,hd']
  rw [show t+((d-2)*q+(r-1))+2=t+2+((d-2)*q+(r-1)) by omega,t2]
  by_cases h : r=0
  · simp only [h,Nat.zero_sub,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    nlinarith only [hd']
  · have r' : r-1+1=r := by omega
    have eq' := congrArg (fun z=>d*z) r'
    simp only [Nat.mul_add,Nat.mul_one] at eq'
    have eq'' := congrArg (fun z=>z*r) hd'
    simp only [Nat.add_mul] at eq''
    nlinarith only [eq',eq'',lt,hd']

theorem static_cap_ceiling {d t a : Nat} (hd : 2≤d) (ha : a∈staticCap d t) : a≤Scale.ceilQ d t := by
  by_cases h : t%d=0
  · simp only [staticCap,if_pos h,List.mem_replicate] at ha
    simp [Scale.ceilQ,h,ha.2]
  · simp only [staticCap,if_neg h,List.mem_append,List.mem_replicate] at ha
    simp only [Scale.ceilQ,h,if_false]
    rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

end Dary.Root.Geometry
