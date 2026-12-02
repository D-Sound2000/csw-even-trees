import Dary.CarryDense

namespace Dary.Carry.Dense
open Profile

theorem coefficient_exchange {F : ℕ→ℕ→ℕ} {j s x : ℕ} (e : exchangeCell F j s x)
    (mid : List ℕ) (r : ℕ) :
    marks ((s::x::mid).map (columnState F j)) r ≤
    marks (((s+1)::(x-1)::mid).map (columnState F j)) r := by
  let Z:=columnState F j
  have swap (a b : ℕ) : marks ((a::b::mid).map Z) r = marks (mid.map Z++[Z a,Z b]) r := by
    have P: (a::b::mid).Perm (mid++[a,b]) := List.perm_append_comm (l₁:=[a,b]) (l₂:=mid)
    simpa only [List.map_append,List.map_cons,List.map_nil] using marks_perm (P.map Z) r
  change marks ((s::x::mid).map Z) r≤marks (((s+1)::(x-1)::mid).map Z) r
  rw [swap,swap]
  have h (i : ℕ) : 1*marks [Z s,Z x] i≤1*marks [Z (s+1),Z (x-1)] i := by
    rcases i with _|(_|(_|i))
    · simpa [Z,columnState] using e.1
    · simpa [Z,columnState] using e.2.1
    · simpa [Z,columnState] using e.2.2
    · simp [marks_past]
  simpa only [Nat.one_mul] using Dary.Far.marks_extend 1 1 h (mid.map Z) r

theorem transfer {d k s x : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) k)
    (lt : k/d+1<k) (sep : s+2≤x) (cap : x≤capacity d (k/d)) (noWithin : x<k) (mid : List ℕ) :
    Root.partitionScore d (by omega) k (s::x::mid)≤Root.partitionScore d (by omega) k ((s+1)::(x-1)::mid) := by
  have e:=below hd prior _ lt _ _ sep cap
  have h:=coefficient_exchange e mid (k%d)
  unfold Root.partitionScore
  simp only [List.map_cons,List.sum_cons,evenCount_past d (show 2≤d by omega) noWithin,
    evenCount_past d (show 2≤d by omega) (show s<k by omega),
    evenCount_past d (show 2≤d by omega) (show s+1<k by omega),
    evenCount_past d (show 2≤d by omega) (show x-1<k by omega),Nat.zero_add]
  exact Nat.add_le_add_left h _

end Dary.Carry.Dense
