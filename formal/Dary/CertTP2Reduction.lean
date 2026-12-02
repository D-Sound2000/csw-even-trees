import Dary.CertTP2Outside

namespace Dary.SparseTP
open Dary Profile

/-- The exact two finite families of the original adjacent-width checker.
The small branch is covered by the finite proof tree emitted in SparseTP. -/
theorem original_tp2_families_of_residual
    (residual : ∀ {d j n : Nat}, 3 ≤ d → d ≤ 10 → d ≤ j → j ≤ 20 →
      max (j+1) (d*(j-1)) ≤ n → n < j*j → predicate d j n)
    {d j n : Nat} (hd : 3 ≤ d) (hj : 2 ≤ j)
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
