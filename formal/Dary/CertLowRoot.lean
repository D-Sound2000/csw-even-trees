import Dary.CertRoomAll
import Dary.CertLowDispatch
import Dary.CertFinite

namespace Dary.CertLow.Room
open Profile Root

/-- The unrestricted root conclusion for all low compact widths in arities
four through eleven. Applies to all allowed middle capacities and residues. -/
theorem low_root {d k s x : Nat} (hd : 4≤d) (hi : d≤11)
    (prior : EarlierColumns d (by omega) k) (hlt : k/d+1<k)
    (hp : 3≤k/d) (high : k/d<d*CertNormalized.digitLo d)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀u∈mid,s≤u ∧ u≤x)
    (ps : k/d≤s) (sh : s<24*(k/d)) (gap : s+2≤x) :
    partitionScore d (by omega) k (s::x::mid)≤evenCount d (by omega) k (s::x::mid).sum ∨
    partitionScore d (by omega) k (s::x::mid)≤partitionScore d (by omega) k ((s+1)::(x-1)::mid) := by
  by_cases far : (d-1)*(k/d+1)*(s+k/d)+x ≤ (d-1)*(k/d)*x
  · exact FarRoot.far_step (by omega) (by omega) prior (by omega) hlt mid len (fun u hu=>(range u hu).1) ps gap far
  have near:=Nat.lt_of_not_ge far
  have top := CertFiniteOrder.low_top (by omega : 3≤d) (by omega : 1≤k/d) near
  exact step_of_low_cell hd prior hlt hp mid len range ps gap near
    (CertFiniteOrder.low_cells hd hi hp high ps sh gap top)
    (fun _ => all_rooms hd hi hp high ps sh gap top)

end Dary.CertLow.Room
