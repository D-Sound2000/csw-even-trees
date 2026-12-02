import Dary.CertRoomSource
import Dary.CertLowEnvelope
import Dary.CertCompactGeometry
import Dary.RootAmplifiedTransfer
import Dary.RootFreeTransfer
import Dary.RootRelative

namespace Dary.CertLow.Room
open Profile Carry Root Root.DirectLow

/-- Reassemble an exceptional direct LOW comparison for the unrestricted list
of middle capacities without creating an ordered-tree isomorphism witness. -/
theorem patch_transfer {d k s x : Nat} (hd : 2≤d) (mid : List Nat)
    (len : mid.length+2=d) (mins : ∀u∈mid,s≤u)
    (cert : patch (evenCount d hd) d (k/d) s x (k%d)) :
    partitionScore d hd k (s::x::mid)≤partitionScore d hd k ((s+1)::(x-1)::mid) := by
  let F:=evenCount d hd
  let r:=pair F (k/d)
  let dd:=naturalDelta (r s) (r x) (r (s+1)) (r (x-1))
  have idx : d*(k/d)+k%d=k := by have := Nat.mod_add_div k d; omega
  rcases cert with ⟨a,b,c,pay⟩
  let mids:=mid.map r
  have adds:=adds_of_nonnegative (r s) (r x) (r (s+1)) (r (x-1)) a b c
  have del:=two_factor_gain adds mids (k%d)
  have scaled:=minimum_le_gain dd (r s) mids (fun z hz=>by
    obtain ⟨u,m,rfl⟩:=List.mem_map.mp hz
    have h:=mins u m
    exact ⟨evenCount_mono hd _ h,evenCount_mono hd _ h⟩) (k%d)
  have ln : mids.length=d-2 := by simp only [mids,List.length_map]; omega
  rw [ln] at scaled
  change F (d*(k/d)+k%d) s+F (d*(k/d)+k%d) x≤F (d*(k/d)+k%d) (s+1)+F (d*(k/d)+k%d) (x-1)+minimumGain dd (d-2) (r s) (k%d) at pay
  rw [idx] at pay
  change F k s+(F k x+(mid.map (F k)).sum)+marks (r s::r x::mids) (k%d) ≤
    F k (s+1)+(F k (x-1)+(mid.map (F k)).sum)+marks (r (s+1)::r (x-1)::mids) (k%d)
  change marks (r (s+1)::r (x-1)::mids) (k%d)=marks (r s::r x::mids) (k%d)+gain dd (marks mids) (k%d) at del
  omega

private theorem source_order {d K p : Nat} (hd : 3≤d) (hp : 0<p)
    (prior : EarlierColumns d (by omega) K) (hlt : p+1<K) :
    CertLow.Order (evenCount d (by omega)) p := by
  have hd' : 2≤d := by omega
  refine ⟨fun n hn=>(evenCount_positive_iff hd' p n).mpr hn,
    fun n hn=>(evenCount_positive_iff hd' (p+1) n).mpr hn,
    fun _ _ h=>evenCount_mono hd' p h, fun _ _ h=>evenCount_mono hd' (p+1) h,?_,?_,?_⟩
  · intro u v _ uv
    simpa only [CertNormalized.Ratio,Nat.mul_comm] using (Dense.scalar_exchanges hd prior hp hlt uv).1
  · intro u v _ uv
    simpa only [CertNormalized.Ratio,Nat.mul_comm] using (Dense.scalar_exchanges hd prior hp hlt uv).2
  · exact Scale.source_order hd prior hlt

/-- The actual low corner for a root proves transfer or direct domination
simultaneously for every target residue and all individual middle sizes. -/
theorem step_of_corner {d k s x : Nat} (hd : 4≤d) (prior : EarlierColumns d (by omega) k)
    (lt : k/d+1<k) (hp : 3≤k/d) (mid : List Nat) (len : mid.length+2=d)
    (range : ∀u∈mid,s≤u ∧ u≤x) (ps : k/d≤s) (gap : s+2≤x)
    (near : (d-1)*(k/d)*x < (d-1)*(k/d+1)*(s+k/d)+x)
    (cover : corner (evenCount d (by omega)) d (k/d) s x) :
    partitionScore d (by omega) k (s::x::mid)≤evenCount d (by omega) k (s::x::mid).sum ∨
    partitionScore d (by omega) k (s::x::mid)≤partitionScore d (by omega) k ((s+1)::(x-1)::mid) := by
  let F:=evenCount d (by omega)
  have hd3 : 3≤d := by omega
  have dp : d*(k/d)≤k := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self k d
  rcases cover with dense|⟨l,h,a,pl,ls,sh,la,ax,growth⟩|⟨l,B,pl,ls,xB,guard⟩|patch
  · right
    have cheap:=Nat.le_trans dense (Nat.min_le_left _ _)
    have cap:=Nat.le_trans dense (Nat.min_le_right _ _)
    apply Dense.transfer hd3 prior lt gap _ (by omega) mid
    simpa only [Dense.capacity,Dense.weight,if_neg (show d≠3 by omega),max_comm] using cap
  · exact Scale.low_growth_step hd3 (by omega) prior lt mid len (fun u hu=>(range u hu).1) ps gap
      (CertLow.growth_at (source_order hd3 (by omega) prior lt) hd (by omega) pl ls sh la ax growth)
  · right
    obtain ⟨support,rho,hr,spread,mass⟩:=mass_of_strong hd prior lt pl ls gap xB guard
    obtain _|y:=x
    · omega
    simp only [Nat.succ_sub_one]
    rcases mass with free|m
    · exact Telescope.free_transfer hd3 prior mid len range (by omega) (by omega) lt support
        (spread.trans (mul_le_mul_of_nonneg_right hr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) (by omega)
    · apply Telescope.source_mass_transfer hd3 prior mid len range (by omega) (by omega) lt support rho hr spread
      · intro t _ ty a ha
        exact local_caps hd hp ps near (by omega : t+1≤y+1) ha
      · exact fun t st ty=>m t st (by omega)
  · right
    exact patch_transfer (by omega) mid len (fun u hu=>(range u hu).1) (patch (k%d) (Nat.zero_le _) (Nat.mod_lt _ (by omega)))

end Dary.CertLow.Room
