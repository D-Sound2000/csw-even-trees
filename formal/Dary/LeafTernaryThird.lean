import Dary.LeafTernaryNear
import Dary.LeafFiniteTable

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def TernaryCells : Prop := ∀ s x : Nat, 2≤s → s<256 → s+2≤x → x≤2*s+3 →
  Dary.CertThird.cell 3 s x

theorem numeric_ternary_third (check : TernaryCells) {k : Nat} (lo : 6<k) (hi : k≤9)
    (prior : EarlierColumns 3 (by decide) k) : NumericAt 3 (by decide) k := by
  let b:=k-6
  have hb : 1≤b := by dsimp [b];omega
  have bd : b≤3 := by dsimp [b];omega
  have kb : k=2*3+b := by dsimp [b];omega
  apply numeric_at_of_extreme_step (by decide) (by omega)
  intro s x mid len gap hboth _ _
  have hmin := fun t ht => (hboth t ht).1
  by_cases small : s<k/3
  · exact Or.inl (FarRoot.vacant_dominated (by decide) (by omega) _ small)
  have hs : 2≤s := by omega
  by_cases far : 2*(s+2)≤x
  · apply FarRoot.far_step (by decide) (by omega) prior (by omega) (by omega) mid len hmin (by omega) gap
    rcases (show k/3=2 ∨ k/3=3 by omega) with eq|eq <;> rw [eq] <;> omega
  right
  rw [kb]
  apply source_transfer_of_gain (by decide) bd mid len
  by_cases big : 256≤s
  · exact large_ternary hb bd big gap (by omega) mid len hmin
  exact Dary.CertThird.numerical (by decide) hb bd mid len hmin (check s x hs (by omega) gap (by omega))

theorem finite_ternary_third_of_cells (check : TernaryCells) {k : Nat} (hk : 0<k) (hkd : k≤9) :
    ColumnExtremality 3 (by decide) (evenTree 3 k (by decide) hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases low : k≤6
    · exact Cherry.finite_cherry_extremality (by decide) hk low
    have prior : EarlierColumns 3 (by decide) k := fun j hj hjk => ih j hjk hj (by omega)
    exact column_of_evenJoins (by decide) hk prior (evenJoins_of_numericAt (by decide) (by omega)
       (numeric_ternary_third check (by omega) hkd prior))

end Dary.Root.Triple
