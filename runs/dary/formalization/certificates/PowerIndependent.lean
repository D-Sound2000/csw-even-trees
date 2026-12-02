import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace Dary.SparseTP

private theorem tangent (a b r : Nat) :
    a^(r+1)+(r+1)*b*a^r ≤ (a+b)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := Nat.mul_le_mul_right (a+b) ih
    rw [←Nat.pow_succ] at step
    have nonneg : 0 ≤ (r+1)*b*a^r*b := Nat.zero_le _
    calc
      _ ≤ (a^(r+1)+(r+1)*b*a^r)*(a+b) := by
        simp only [Nat.pow_succ]
        nlinarith only [nonneg]
      _ ≤ _ := step

/-- Integer weighted AM–GM with n equal entries and one exceptional entry.
Bernoulli's tangent removes the need for logarithms or a real-power argument. -/
private theorem step_bound {a n : Nat} (an : a ≤ n) (hn : 0 < n) :
    (n+1)^(n+1)*(n-a)^n ≤ n^n*(n+1-a)^(n+1) := by
  let t := n-a
  have ta : t+a=n := Nat.sub_add_cancel an
  have delta : n+1-a=t+1 := by dsimp [t]; omega
  have id : (n+1)*t+a = n*(t+1) := by nlinarith only [ta]
  have lin := tangent ((n+1)*t) a n
  rw [id,Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at lin
  apply Nat.le_of_mul_le_mul_left (c:=n) _ hn
  calc
    n*((n+1)^(n+1)*t^n) = (t+a)*((n+1)^(n+1)*t^n) :=
      congrArg (fun w => w*((n+1)^(n+1)*t^n)) ta.symm
    _ = (n+1)^(n+1)*t^(n+1)+(n+1)*a*((n+1)^n*t^n) := by
      simp only [Nat.pow_succ]; ring1
    _ ≤ n^(n+1)*(t+1)^(n+1) := lin
    _ = n*(n^n*(n+1-a)^(n+1)) := by rw [delta,Nat.pow_succ n n]; ring1

theorem fixed_deficit_power {a start C d : Nat} (apos : a < start)
    (base : start^start ≤ C*(start-a)^start) (hd : start ≤ d) :
    d^d ≤ C*(d-a)^d := by
  induction d,hd using Nat.le_induction with
  | base => exact base
  | succ d hd ih =>
    have h := step_bound (a:=a) (n:=d) (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_right (c:=(d-a)^d) _ (Nat.pow_pos (by omega))
    calc
      _ ≤ d^d*(d+1-a)^(d+1) := h
      _ ≤ (C*(d-a)^d)*(d+1-a)^(d+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring1

/-- Both uniform constants used to control the error contributed by copies
confined to one child follow from the same discrete comparison. -/
theorem full_child_power {d : Nat} (hd : 4 ≤ d) : d^d ≤ 16*(d-2)^d :=
  fixed_deficit_power (a:=2) (start:=4) (by decide) (by decide) hd

theorem star_child_power {q t : Nat} (hq : 0 < q) (ht : t ≤ q+2) :
    (q+1)^t ≤ 8*q^t := by
  have bound : (q+1)^(q+1) ≤ 4*q^(q+1) := by
    simpa using fixed_deficit_power (a:=1) (start:=2) (d:=q+1) (by decide) (by decide) (by omega)
  have cap : (q+1)^(q+2) ≤ 8*q^(q+2) := by
    have scale := Nat.mul_le_mul bound (show q+1 ≤ 2*q by omega)
    calc
      _ = (q+1)^(q+1)*(q+1) := Nat.pow_succ _ _
      _ ≤ (4*q^(q+1))*(2*q) := scale
      _ = _ := by rw [Nat.pow_succ q (q+1)]; ring1
  let m := q+2-t
  have dep : t+m=q+2 := by dsimp [m]; omega
  apply Nat.le_of_mul_le_mul_right (c:=q^m) _ (Nat.pow_pos hq)
  calc
    (q+1)^t*q^m ≤ (q+1)^t*(q+1)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (q+1)^(q+2) := by rw [←Nat.pow_add,dep]
    _ ≤ 8*q^(q+2) := cap
    _ = 8*q^t*q^m := by rw [←dep,Nat.pow_add]; ring1

end Dary.SparseTP
