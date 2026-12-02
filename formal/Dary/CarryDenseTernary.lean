import Dary.DenseSeed
namespace Dary.Carry.Dense
open Profile

def ternaryCap (j : ℕ) := (5*(j+1)+1)/2

private def smallRow (j : ℕ) :=
  let f := fun i n => evalFuel 3 n i n
  let cap:=ternaryCap j
  (List.range (cap+1)).all fun s =>
    (List.range (cap+1)).all fun x => decide (s+2≤x → exchangeCell f j s x)

private theorem row_sound {j s x : ℕ} (ok : smallRow j=true) (sep : s+2≤x) (cap : x≤ternaryCap j) :
    exchangeCell (evenCount 3 (by decide)) j s x := by
  unfold smallRow at ok
  have fs := List.all_eq_true.mp ok s (List.mem_range.mpr (by omega))
  have fx := List.all_eq_true.mp fs x (List.mem_range.mpr (by omega))
  have corr : (fun i n => evalFuel 3 n i n) = evenCount 3 (by decide) :=
    funext fun i=>funext fun n=>evalFuel_correct _ (by decide) _ _ _ le_rfl
  rw [←corr]
  exact of_decide_eq_true fx sep

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem row_1 : smallRow 1=true := by decide +kernel
private theorem row_2 : smallRow 2=true := by decide +kernel
private theorem row_3 : smallRow 3=true := by decide +kernel
private theorem row_4 : smallRow 4=true := by decide +kernel
private theorem row_5 : smallRow 5=true := by decide +kernel
private theorem row_6 : smallRow 6=true := by decide +kernel
private theorem row_7 : smallRow 7=true := by decide +kernel
private theorem row_8 : smallRow 8=true := by decide +kernel
private theorem row_9 : smallRow 9=true := by decide +kernel
private theorem row_10 : smallRow 10=true := by decide +kernel

theorem ternary_seed {j s x : ℕ} (hj : 1≤j) (hj' : j≤10) (sep : s+2≤x) (cap : x≤ternaryCap j) :
    exchangeCell (evenCount 3 (by decide)) j s x := by
  apply row_sound _ sep cap
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl := (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 by omega)
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
end Dary.Carry.Dense
