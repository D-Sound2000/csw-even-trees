import Dary.RootGeometry
namespace Dary.Carry.Dense

/-- Failure of the pure (degree-zero) far test leaves enough combined capacity
to pay the curvature multiplier on every intervening centered difference. -/
theorem pure_room {d p s x t : ℕ} (hd : 3≤d) (hp : 2≤p) (full : d*p≤x)
    (notFar : (d-1)*p*x<(d-1)*p*(s+p)+x) (tx : t+2≤x) :
    t+(staticCap d (t+1)).sum≤(d-1)*s := by
  have bound:=Root.Geometry.static_sum_bound (show 2≤d by omega) tx
  by_cases three : d=3
  · subst d
    norm_num at notFar bound ⊢
    have p3 : 3≤2*p := by omega
    have dx:=Nat.mul_le_mul_right (x-3*p) p3
    have ex : x=(x-3*p)+3*p := by omega
    have margin : 3*x+6*p*p≤2*p*x+9*p := by
      rw [ex] at ⊢
      nlinarith only [dx]
    by_contra bad
    have hs : 6*s+9≤4*x := by omega
    have h:=Nat.mul_le_mul_right p hs
    nlinarith only [h,notFar,margin]
  · have d4 : 4≤d := by omega
    let a:=(d-1)*p
    have a2 := Nat.mul_le_mul_left (d-1) hp
    have da : d≤a := by dsimp only [a]; omega
    have am : a≤a*(d-3) := by simpa using Nat.mul_le_mul_left a (show 1≤d-3 by omega)
    have extra : d≤a*(d-3) := da.trans am
    have ex : d=(d-3)+3 := by omega
    have paid : d*x+(a*d)*p≤a*((d-3)+1)*x := by
      have e:=Nat.mul_le_mul_right x extra
      have f:=Nat.mul_le_mul_left a full
      nlinarith only [e,f]
    have twice : 2*x≤d*s := by
      by_contra bad
      have lh:=Nat.mul_le_mul_left a (show d*s≤2*x by omega)
      have strong:=Nat.mul_lt_mul_of_pos_left notFar (show 0<d by omega)
      change d*(a*x)<d*(a*(s+p)+x) at strong
      have identity : a*((d-3)+1)*x+2*a*x=d*(a*x) := by
        nth_rw 2 [ex]
        ring1
      nlinarith only [lh,strong,paid,identity]
    have mul :=Nat.mul_le_mul_left (d-1) twice
    have eq : (2*d-2)*x=(d-1)*(2*x) := by
      rw [show 2*d-2=2*(d-1) by omega]; ring1
    rw [eq] at bound
    have room : d*(t+(staticCap d (t+1)).sum+2)≤d*((d-1)*s) := by
      calc
        _ ≤ _ := bound.trans mul
        _ = _ := by ring1
    have H := Nat.le_of_mul_le_mul_left room (show 0<d by omega)
    omega
end Dary.Carry.Dense
