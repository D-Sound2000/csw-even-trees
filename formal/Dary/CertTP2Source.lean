import Dary.LeafGrowth
import Dary.RootProfile
import Dary.SparseTPBase
import Dary.CertTP2Cutoff

namespace Dary.SparseTP
open Dary Profile

/-- A denominator-free transfer from the larger-column clone and smaller-column deletion.
The fee w equals zero for a weak determinant and one for a strong determinant. -/
theorem clear_nat (n j t w K f g fp gp : Nat) (ht : 0 < t)
    (deletion : t*fp ≤ (n+1)*f) (cloning : (n+j+1)*g ≤ n*gp)
    (budget : w*t + K*n*(n+1) ≤ K*t*(n+j+1)) :
    w*(f*g) + K*n*(g*fp) ≤ K*n*(f*gp) := by
  apply Nat.le_of_mul_le_mul_left (c := t) _ ht
  calc
    t*(w*(f*g) + K*n*(g*fp)) =
        (w*t)*(f*g) + (K*n*g)*(t*fp) := by ring1
    _ ≤ (w*t)*(f*g) + (K*n*g)*((n+1)*f) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ deletion) _
    _ = (w*t+K*n*(n+1))*(f*g) := by ring1
    _ ≤ (K*t*(n+j+1))*(f*g) := Nat.mul_le_mul_right _ budget
    _ = (K*t*f)*((n+j+1)*g) := by ring1
    _ ≤ (K*t*f)*(n*gp) := Nat.mul_le_mul_left _ cloning
    _ = t*(K*n*(f*gp)) := by ring1

theorem root_delete_bound {d j n : Nat} (hd : 2 ≤ d) (hj : 0 < j) (hn : 0 < n)
    (prior : ColumnExtremality d hd (evenTree d j hd hj)) :
    (n+1-j)*evenCount d hd j (n+1) ≤ (n+1)*evenCount d hd j n := by
  let p := evenTree d j hd hj
  have hp : 0 < leaves p := by simpa only [p,leaves_evenTree] using hj
  have bound := source_deletion_growth hd p hp prior n
  simpa [p, sourceColumn, hn, leaves_evenTree, Root.copies_even_eq_evenCount] using bound

theorem root_clone_bound {d j n : Nat} (hd : 2 ≤ d) (hj : 0 < j) (hn : 0 < n)
    (prior : ColumnExtremality d hd (evenTree d j hd hj)) :
    (n+j)*evenCount d hd j n ≤ n*evenCount d hd j (n+1) := by
  let p := evenTree d j hd hj
  have bound := source_cloning_growth hd p prior n
  simpa [p, sourceColumn, hn, leaves_evenTree, Root.copies_even_eq_evenCount] using bound

/-- A reusable source-level call site for either certificate budget.
The two smaller pattern-width assumptions apply to genuine leaf-induced subtree counts. -/
theorem root_weighted {d j n w K : Nat}
    (hd : 2 ≤ d) (hj : 0 < j) (hn : j+1 ≤ n)
    (priorj : ColumnExtremality d hd (evenTree d j hd hj))
    (priorg : ColumnExtremality d hd (evenTree d (j+1) hd (Nat.succ_pos _)))
    (budget : w*(n+1-j) + K*n*(n+1) ≤ K*(n+1-j)*(n+j+1)) :
    w*(evenCount d hd j n * evenCount d hd (j+1) n) +
      K*n*(evenCount d hd (j+1) n * evenCount d hd j (n+1)) ≤
      K*n*(evenCount d hd j n * evenCount d hd (j+1) (n+1)) := by
  have hdel := root_delete_bound hd hj (show 0<n by omega) priorj
  have hclone := root_clone_bound hd (Nat.succ_pos j) (show 0<n by omega) priorg
  apply clear_nat n j (n+1-j) w K _ _ _ _ (by omega) hdel _ budget
  simpa only [Nat.add_assoc] using hclone

end Dary.SparseTP
