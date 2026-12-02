import Dary.CarryHomogeneousGeometry
import Dary.CarryProductBudget
namespace Dary.Carry.Dense
open Profile Root

theorem pure_far {d p s x : ℕ} (hd : 3≤d) (hp : 2≤p) (prior : EarlierColumns d (by omega) (d*p))
    (ps : p≤s) (gap : s+2≤x) (far : (d-1)*p*(s+p)+x≤(d-1)*p*x)
    (mid : List ℕ) (len : mid.length+2=d) (small : ∀i∈mid,s≤i) :
    partitionScore d (by omega) (d*p) (s::x::mid)≤evenCount d (by omega) (d*p) (s::x::mid).sum ∨
    partitionScore d (by omega) (d*p) (s::x::mid)≤partitionScore d (by omega) (d*p) ((s+1)::(x-1)::mid) := by
  let hd2 : 2≤d := by omega
  let F:=evenCount d hd2
  let T:=d-1
  let q:=T*s
  have p3:=Nat.mul_le_mul_right p hd
  have pk : p<d*p := by omega
  have budget : q≤s+mid.sum := by
    have b:=FarRoot.min_sum s mid small
    have e : q=s+mid.length*s := by
      dsimp [q,T]; rw [show d-1=mid.length+1 by omega]; ring1
    omega
  have hs : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have hx : (0:ℚ)<x := by exact_mod_cast (show 0<x by omega)
  have hclone:=FarRoot.clone_prior hd2 prior (show 0<p by omega) pk s
  have hdel:=FarRoot.delete_prior hd2 prior (show 0<p by omega) pk (show 0<x by omega)
  have qeq : (q:ℚ)=(T:ℚ)*s := by dsimp [q]; push_cast; rfl
  have cut : (T:ℚ)*p*(s+p)+x≤T*p*x := by exact_mod_cast far
  have rule : ((q:ℚ)+1)*s*x≤q*(s+p)*((x:ℚ)-p) := by
    rw [qeq]
    linarith only [mul_le_mul_of_nonneg_right cut hs.le]
  have dd : ((x:ℚ)-p)*F p x≤(x:ℚ)*F p (x-1) := by
    rw [←Nat.cast_sub (show p≤x by omega)]
    exact_mod_cast hdel
  have reverse:=Far.relative_factors (s:ℚ) x q p p (F p s) (F p (s+1)) (F p x) (F p (x-1))
    hs hx (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast (show p≤x by omega))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hclone) dd rule
  have credit : (q+1)*(F p s*F p x)≤q*(F p (s+1)*F p (x-1)) := by exact_mod_cast reverse
  apply FarRoot.relative_crossing_step hd2 (by omega) mid budget gap _ (evenCount_payment hd (by omega))
  dsimp only
  obtain ⟨hq,hr⟩:=quotient_remainder d p 0 (by omega) (by omega)
  simp only [Nat.add_zero] at hq hr
  rw [hq,hr]
  let M:=marks (mid.map (columnState F p)) 0
  have h:=Nat.mul_le_mul_right M credit
  simp only [List.map_cons,marks_cons_zero,columnState]
  change (q+1)*(F p s * (F p x*M))≤q*(F p (s+1)*(F p (x-1)*M))
  linarith only [h]

end Dary.Carry.Dense
