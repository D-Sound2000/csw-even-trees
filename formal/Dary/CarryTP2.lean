import Dary.CarryTP2Induction
import Dary.SparseTP

namespace Dary.Carry.TP
open Dary.Profile

/-- Adjacent-width total positivity with its extra reserve, using the
kernel-checked finite determinant declarations. -/
theorem below {d K : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (j : ℕ) (hj : 0<j) (hK : j+1<K) (n : ℕ) (hn : j+1≤n) :
    SparseTP.predicate d j n :=
  below_of_residual (fun {_ _ _} => SparseTP.residual) hd prior j hj hK n hn

theorem all_weak {d K : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (j : ℕ) (hK : j+1<K) (n : ℕ) :
    let F:=evenCount d (show 2≤d by omega)
    F (j+1) n*F j (n+1)≤F j n*F (j+1) (n+1) :=
  all_weak_of_residual (fun {_ _ _} => SparseTP.residual) hd prior j hK n

theorem ratios_ordered {d K j : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hK : j+1<K) {s n : ℕ} (hs : j≤s) (h : s≤n) :
    let F:=evenCount d (show 2≤d by omega)
    (F (j+1) s:ℚ)/F j s ≤ (F (j+1) n:ℚ)/F j n := by
  let F:=evenCount d (show 2≤d by omega)
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    apply le_trans ih
    have f : (0:ℚ)<F j t := by exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) j t).2 (by omega)
    have f' : (0:ℚ)<F j (t+1) := by exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) j _).2 (by omega)
    apply (div_le_div_iff₀ f f').mpr
    have bound := all_weak hd prior j hK t
    change F (j+1) t*F j (t+1)≤F j t*F (j+1) (t+1) at bound
    rw [mul_comm (F j t)] at bound
    exact_mod_cast bound

end Dary.Carry.TP
