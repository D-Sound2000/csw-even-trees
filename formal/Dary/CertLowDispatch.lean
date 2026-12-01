import Dary.CertRoomTransfer

namespace Dary.CertLow.Room
open Profile Root

/-- Use each alternative in the original finite LOW certificate. Only its
signed case needs the independently checked stronger payment for within-child
copies. The other alternatives already settle the root comparison. -/
theorem step_of_low_cell {d k s x : Nat} (hd : 4≤d)
    (prior : EarlierColumns d (by omega) k) (lt : k/d+1<k) (hp : 3≤k/d)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀u∈mid,s≤u ∧ u≤x)
    (ps : k/d≤s) (gap : s+2≤x)
    (near : (d-1)*(k/d)*x < (d-1)*(k/d+1)*(s+k/d)+x)
    (cell : CertFiniteOrder.lowCell (evenCount d (by omega)) d (k/d) s x)
    (signed_payment : CertLow.signed (evenCount d (by omega)) d (k/d) s x →
      corner (evenCount d (by omega)) d (k/d) s x) :
    partitionScore d (by omega) k (s::x::mid)≤evenCount d (by omega) k (s::x::mid).sum ∨
      partitionScore d (by omega) k (s::x::mid)≤partitionScore d (by omega) k ((s+1)::(x-1)::mid) := by
  apply step_of_corner hd prior lt hp mid len range ps gap near
  rcases cell with dense|grow|signed|patch
  · exact Or.inl dense
  · exact Or.inr (Or.inl ⟨s,s,x,ps,le_rfl,le_rfl,gap,le_rfl,grow⟩)
  · exact signed_payment signed
  · exact Or.inr (Or.inr (Or.inr patch))

end Dary.CertLow.Room
