import Dary.TP2Source

namespace Dary.SparseTP
open Dary Profile

private theorem elementary_identity (n j t : Nat) (h : t+j=n+1) :
    t*(n+j+1)+j*j = n*(n+1)+(n+1) := by
  have h' := congrArg (fun a : Nat => a*(n+j+1)) h
  dsimp at h'
  nlinarith only [h']

theorem weak_budget_nat (n j t : Nat) (h : t+j=n+1) (hj : j*j ≤ n+1) :
    n*(n+1) ≤ t*(n+j+1) := by
  have hi := elementary_identity n j t h
  omega

theorem strong_budget_nat (n j t K : Nat) (h : t+j=n+1)
    (hj : j*j ≤ n) (hp : j*j+1 ≤ K+j) (hK : 1 ≤ K) :
    t + K*n*(n+1) ≤ K*t*(n+j+1) := by
  let a := n-j*j
  have ha : a+j*j=n := Nat.sub_add_cancel hj
  have hb : a ≤ K*a := by simpa using Nat.mul_le_mul_right a hK
  have ht : t ≤ K+a := by omega
  have hcost : t+K*(j*j) ≤ K*(n+1) := by
    have hn : n+1=a+j*j+1 := by omega
    rw [hn]
    nlinarith only [ht,hb]
  have hi := congrArg (fun x : Nat => K*x) (elementary_identity n j t h)
  dsimp at hi
  nlinarith only [hi,hcost]

theorem outside_residual {d j n : Nat} (hd : 2 ≤ d) (hj : 0 < j) (hn : j+1 ≤ n)
    (priorj : ColumnExtremality d hd (evenTree d j hd hj))
    (priorg : ColumnExtremality d hd (evenTree d (j+1) hd (Nat.succ_pos _)))
    (cut : (n < d*j-1 ∧ j*j ≤ n+1) ∨ j*j ≤ n) : predicate d j n := by
  have hsub : n+1-j+j=n+1 := Nat.sub_add_cancel (by omega)
  have hweak : j*j ≤ n+1 := by rcases cut with h|h <;> omega
  unfold predicate
  rw [dif_pos hd]
  dsimp only
  by_cases branch : n < d*j-1
  · rw [if_pos branch]
    have budget := weak_budget_nat n j (n+1-j) hsub hweak
    have h := root_weighted (w:=0) (K:=1) hd hj hn priorj priorg (by simpa using budget)
    apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
    simpa using h
  · rw [if_neg branch]
    have hbig : j*j ≤ n := by rcases cut with h|h <;> omega
    have hK : 1 ≤ 2^j := by
      have hpos : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
      omega
    have budget := strong_budget_nat n j (n+1-j) (2^j) hsub hbig
      (quadratic_cutoff_constant j) hK
    have h := root_weighted (w:=1) (K:=2^j) hd hj hn priorj priorg (by simpa using budget)
    simpa using h

/-- The exact two finite families of the original adjacent-width checker.
The small branch is covered by the finite proof tree emitted in SparseTP. -/
theorem original_tp2_families {d j n : Nat} (hd : 3 ≤ d) (hj : 2 ≤ j)
    (family : (d ≤ 17 ∧ j ≤ 7 ∧ j < d) ∨ (d ≤ 10 ∧ d ≤ j ∧ j ≤ 20))
    (hl : max (j+1) (d*(j-1)) ≤ n) (_hu : n < 2*j*j)
    (priorj : ColumnExtremality d (by omega) (evenTree d j (by omega) (by omega)))
    (priorg : ColumnExtremality d (by omega) (evenTree d (j+1) (by omega) (by omega))) :
    predicate d j n := by
  have hn : j+1 ≤ n := (Nat.le_max_left _ _).trans hl
  have hbranch : d*(j-1) ≤ n := (Nat.le_max_right _ _).trans hl
  by_cases small : n<j*j
  · rcases family with a|b
    · have jd : j+1 ≤ d := by omega
      have h₁ := Nat.mul_le_mul_right (j-1) jd
      have h₂ := Nat.mul_le_mul_right j jd
      have hp : j-1+1=j := Nat.sub_add_cancel (by omega)
      have h₃ := congrArg (fun a : Nat => (j+1)*a) hp
      dsimp at h₃
      have hsq : j*j ≤ n+1 := by nlinarith only [h₁,h₃,hbranch]
      have hnext : j*j+2 ≤ d*j := by nlinarith only [h₂,hj]
      exact outside_residual (by omega) (by omega) hn priorj priorg
        (Or.inl ⟨by omega,hsq⟩)
    · exact residual hd b.1 b.2.1 b.2.2 hl small
  · exact outside_residual (by omega) (by omega) hn priorj priorg (Or.inr (by omega))

end Dary.SparseTP
