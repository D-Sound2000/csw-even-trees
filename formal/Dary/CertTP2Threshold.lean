import Dary.CertTP2Cutoff
import Mathlib.Data.Nat.Factorial.Basic

namespace Dary.SparseTP

/-- Cubic growth is paid by the next factorial factor uniformly. -/
private theorem cube_step {d : Nat} (hd : 4 ≤ d) : (d+1)^3 ≤ (d+1)*d^3 := by
  have sm : d+1 ≤ d*2 := by omega
  have sq := Nat.mul_le_mul sm sm
  have jump := Nat.mul_le_mul_left (d*d) hd
  have p : (d+1)^2 ≤ d^3 := by nlinarith only [sq,jump]
  have m := Nat.mul_le_mul_left (d+1) p
  nlinarith only [m]

theorem factorial_cubic {d : Nat} (hd : 11 ≤ d) : 4096*d^3 ≤ d.factorial := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.factorial_succ]
    have m := Nat.mul_le_mul_left 4096 (cube_step (d:=d) (by omega))
    have b := Nat.mul_le_mul_left (d+1) ih
    nlinarith only [m,b]

theorem star_factorial_square {j : Nat} (hj : 8 ≤ j) : 256*j^2 ≤ j.factorial := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [Nat.factorial_succ]
    have b := Nat.mul_le_mul_left (j+1) ih
    have m := Nat.mul_le_mul_left j (show 2 ≤ j by omega)
    have small : j+1 ≤ j^2 := by nlinarith only [m,hj]
    have scaled := Nat.mul_le_mul_left (256*(j+1)) small
    nlinarith only [scaled,b]

def expCost (d j : Nat) := 1024*j^2*d*2^(j/d)

private theorem quot_step {d j : Nat} (hd : 0 < d) : (j+1)/d ≤ j/d+1 := by
  rw [Nat.succ_div]
  split <;> omega

private theorem expCost_step {d j : Nat} (hd : 3 ≤ d) (hj : 5 ≤ j) :
    expCost d (j+1) ≤ expCost d j*d := by
  have p : 2^((j+1)/d) ≤ 2^(j/d)*2 := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (quot_step (by omega))
  have j5 := Nat.mul_le_mul_left j hj
  have d3 := Nat.mul_le_mul_left (j*j) hd
  have s : (j+1)^2*2 ≤ j^2*d := by nlinarith only [j5,d3,hj]
  unfold expCost
  calc
    _ ≤ 1024*(j+1)^2*d*(2^(j/d)*2) := Nat.mul_le_mul_left _ p
    _ = (1024*d*2^(j/d))*((j+1)^2*2) := by ring1
    _ ≤ (1024*d*2^(j/d))*(j^2*d) := Nat.mul_le_mul_left _ s
    _ = _ := by ring1

private theorem propagate {d J j : Nat} (hd : 3 ≤ d) (hJ : 5 ≤ J)
    (dJ : d ≤ J) (start : expCost d J ≤ d^(J-d)) (hj : J ≤ j) :
    expCost d j ≤ d^(j-d) := by
  induction j,hj using Nat.le_induction with
  | base => exact start
  | succ j hj ih =>
    have exp : j+1-d=(j-d)+1 := by omega
    rw [exp,Nat.pow_succ]
    exact le_trans (expCost_step hd (by omega)) (Nat.mul_le_mul_right _ ih)

private theorem exp_large_start {d : Nat} (hd : 11 ≤ d) : expCost d (2*d) ≤ d^(2*d-d) := by
  have div : 2*d/d=2 := Nat.mul_div_cancel _ (by omega)
  have diff : 2*d-d=d := by omega
  have power : 16384 ≤ d^5 := le_trans (by decide : 16384 ≤ 11^5) (Nat.pow_le_pow_left hd 5)
  have exp8 : d^8 ≤ d^d := Nat.pow_le_pow_right (by omega) (by omega)
  have scaled := Nat.mul_le_mul_right (d^3) power
  have m : d^5*d^3=d^8 := by ring1
  unfold expCost
  rw [div,diff,show (2:Nat)^2=4 by decide]
  calc
    _ = 16384*d^3 := by ring1
    _ ≤ d^8 := m ▸ scaled
    _ ≤ _ := exp8

private theorem small_starts {d : Nat} (lo : 3 ≤ d) (hi : d ≤ 10) : expCost d 21 ≤ d^(21-d) := by
  have cases : d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst d <;> decide

private theorem subtract_allowance {d j : Nat} (hd : 0 < d) (hj : 0 < j)
    (h : expCost d j ≤ d^(j-d)) : 512*j^2*d*2^(j/d) ≤ d^(j-d)-d := by
  have p : 0 < (2:Nat)^(j/d) := Nat.pow_pos (by decide)
  have pos : 0 < 512*j^2*2^(j/d) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hj)) p
  have pay : d ≤ 512*j^2*d*2^(j/d) := by
    have ha := Nat.mul_le_mul_left d (Nat.succ_le_of_lt pos)
    simpa only [Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ha
  unfold expCost at h
  have e : 1024*j^2*d*2^(j/d) = 2*(512*j^2*d*2^(j/d)) := by ring1
  omega

/-- The uniform estimate used outside the two finite TP2 parameter families.
It applies for every full-root width j≥d at d≥11, and all j≥21 at 3≤d≤10. -/
theorem full_width_threshold {d j : Nat} (hd : 3 ≤ d) (dj : d ≤ j)
    (large : 11 ≤ d ∨ 21 ≤ j) :
    512*j^2*d*2^(j/d) ≤ max d.factorial (d^(j-d)-d) := by
  by_cases huge : 11 ≤ d
  · by_cases first : j < 2*d
    · have div : j/d=1 := by
        have h2 : j/d < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr first
        have h1 : 1 ≤ j/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa)
        omega
      rw [div,Nat.pow_one]
      have sq := Nat.pow_le_pow_left first.le 2
      have scaled := Nat.mul_le_mul_left (1024*d) sq
      apply le_trans ?_ (Nat.le_max_left _ _)
      apply le_trans ?_ (factorial_cubic huge)
      nlinarith only [scaled]
    · apply le_trans ?_ (Nat.le_max_right _ _)
      exact subtract_allowance (by omega) (by omega) (propagate hd (by omega : 5 ≤ 2*d)
        (by omega) (exp_large_start huge) (by omega))
  · apply le_trans ?_ (Nat.le_max_right _ _)
    exact subtract_allowance (by omega) (by omega) (propagate hd (by decide : 5 ≤ 21)
      (by omega) (small_starts hd (by omega)) (by omega))

end Dary.SparseTP
