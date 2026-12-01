import Dary.LeafTernaryWide
import Dary.LeafTernaryCover
import Dary.LeafTernaryThird
import Dary.RootCoverage

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.Root.Coverage

/-- This integer top is precisely the last position before the far threshold. -/
theorem le_top {p s x : Nat} (hp : 0<p) (near : 2*p*x<2*(p+1)*(s+p)+x) : x≤top p s := by
  unfold top
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*p-1)).2
  have mul := congrArg (·*x) (show 2*p-1+1=2*p by omega)
  simp only [Nat.add_mul,Nat.one_mul] at mul
  rw [Nat.mul_comm x]
  omega

def SmallInput := ∀ {p s x : Nat}, 3≤p → p≤4 → p≤s → s<256 → s+2≤x → x≤top p s →
  good (evenCount 3 (by decide)) p s x

def CompactInput := Dary.CertNormalized.On
  (fun p=>Dary.CertNormalized.On (row (evenCount 3 (by decide)) p) p (64*p)) 5 24

theorem seed_numeric (finite : SmallInput) {k : Nat} (lo : 9<k) (hi : k<15)
    (prior : EarlierColumns 3 (by decide) k) : NumericAt 3 (by decide) k := by
  let p:=k/3
  have p3 : 3≤p := by dsimp [p];omega
  have p4 : p≤4 := by dsimp [p];omega
  have next : p+1<k := by dsimp [p];omega
  apply numeric_at_of_extreme_step (by decide) (by omega)
  intro s x mid len gap bounds _ _
  by_cases zero : s<p
  · exact Or.inl (FarRoot.vacant_dominated (by decide) (by omega) _ zero)
  have mins := fun u hu=>(bounds u hu).1
  by_cases far : 2*(p+1)*(s+p)+x≤2*p*x
  · exact FarRoot.far_step (by decide) (by omega) prior (by omega : 0<p) next mid len mins (by omega) gap far
  have near := Nat.lt_of_not_ge far
  by_cases small : s<256
  · exact Or.inr (covered_transfer prior (by omega : 0<p) next gap mid len bounds
      (finite p3 p4 (by omega) small gap (le_top (by omega) near)))
  by_cases narrow : 4*x≤5*s
  · exact Or.inr (small_seed_near prior p3 p4 (by omega) gap narrow mid len bounds)
  have limit : 3*x≤5*s := by
    rcases (show p=3 ∨ p=4 by omega) with h|h <;> rw [h] at near <;> omega
  exact small_seed_wide prior p3 p4 (by omega) gap (by omega) limit mid len mins

theorem seed_base (lower : Triple.TernaryCells) (small : SmallInput) : TernaryBase := by
  intro k hk hi
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases low : k≤9
    · exact Triple.finite_ternary_third_of_cells lower hk low
    have prior : EarlierColumns 3 (by decide) k := fun j hj jlt => ih j jlt hj (by omega)
    apply column_of_evenJoins (by decide) hk prior
    apply evenJoins_of_numericAt (by decide) (by omega)
    by_cases top : k=15
    · subst k
      exact Dense.homogeneous_numeric (d:=3) (p:=5) (by decide) (by decide) prior
    exact seed_numeric small (by omega) (by omega) prior

theorem compact_low (cert : CompactInput) : TernaryLow := by
  intro k s x lo hi _ next prior mid region small
  obtain ⟨len,gap,range,smin,far⟩:=region
  have cap:=le_top (by omega : 0<k/3) far
  exact Or.inr (covered_transfer prior (by omega) next gap mid len range
    (cert (k/3) lo hi s smin small x gap (by omega)))

end Dary.Root.TernaryEndpoint
