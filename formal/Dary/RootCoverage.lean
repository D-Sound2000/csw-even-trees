import Dary.RootOuter
import Dary.RootCompact
import Dary.CarryHomogeneous
import Dary.Binary

namespace Dary.Root.Coverage
open Profile Carry

def tailStart (d p : Nat) := if d=3 then (if 24≤p then 12 else 64)*p else 24*p

def outcome (d k s x : Nat) (hd : 2≤d) (mid : List Nat) : Prop :=
  partitionScore d hd k (s::x::mid) ≤ evenCount d hd k (s::x::mid).sum ∨
    partitionScore d hd k (s::x::mid) ≤ partitionScore d hd k ((s+1)::(x-1)::mid)

def region (d k s x : Nat) (mid : List Nat) :=
  mid.length+2=d ∧ s+2≤x ∧ (∀a∈mid,s≤a ∧ a≤x) ∧ k/d≤s ∧
    (d-1)*(k/d)*x < (d-1)*(k/d+1)*(s+k/d)+x

/-- Only mixed residues above the base widths and after the far-root reduction. -/
def Tail : Prop := ∀ {d k s x : Nat} (hd : 3≤d), d≤11 → (d=3 → 5≤k/d) → 3≤k/d →
  k%d≠0 → k/d+1<k → EarlierColumns d (by omega) k → ∀ mid,
  region d k s x mid → tailStart d (k/d)≤s → outcome d k s x (by omega) mid

/-- The finite-width band at ternary arity still ranges over every middle
capacity. The lower and upper endpoints are the genuine unscaled integers. -/
def TernaryLow : Prop := ∀ {k s x : Nat}, 5≤k/3 → k/3<24 → k%3≠0 → k/3+1<k →
  EarlierColumns 3 (by decide) k → ∀ mid, region 3 k s x mid →
  s<64*(k/3) → outcome 3 k s x (by decide) mid

def OtherLow : Prop := ∀ {d k s x : Nat} (hd : 4≤d), d≤11 → 3≤k/d →
  k/d<d*CertNormalized.digitLo d → k/d+1<k → EarlierColumns d (by omega) k →
  ∀ mid, region d k s x mid → s<24*(k/d) → outcome d k s x (by omega) mid

def TernaryBase : Prop := ∀ k (hk : 0<k), k≤15 →
  ColumnExtremality 3 (by decide) (evenTree 3 k (by decide) hk)

theorem middle_at (tail : Tail) (otherLow : OtherLow)
    {d k : Nat} (hd : 3≤d) (hi : d≤11) (terLow : d=3 → TernaryLow) (hk : 3*d<k) (ter : d=3 → 15<k)
    (prior : EarlierColumns d (by omega) k) : NumericAt d (by omega) k := by
  let p:=k/d
  have hp : 3≤p := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (by omega)
  have tp (e : d=3) : 5≤p := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (by have := ter e; omega)
  have dp : d*p≤k := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self k d
  have hlt : p+1<k := by
    have b := Nat.mul_le_mul_right p hd
    nlinarith only [dp,b,hp]
  by_cases zero : k%d=0
  · have e : d*p=k := by dsimp only [p]; have h := Nat.mod_add_div k d; rw [zero,Nat.zero_add] at h; exact h
    exact e ▸ Dense.homogeneous_numeric hd (by omega : 2≤p) (e.symm ▸ prior)
  apply numeric_at_of_extreme_step (by omega) (by omega)
  intro s x mid len gap bounds _ _
  by_cases vacant : s<p
  · exact Or.inl (FarRoot.vacant_dominated (by omega) (by omega) _ vacant)
  by_cases far : (d-1)*(p+1)*(s+p)+x≤(d-1)*p*x
  · exact FarRoot.far_step hd (by omega) prior (by omega) hlt mid len
      (fun a ha=>(bounds a ha).1) (by omega) gap far
  have live : region d k s x mid := ⟨len,gap,bounds,by omega,Nat.lt_of_not_ge far⟩
  by_cases big : tailStart d p≤s
  · exact tail hd hi tp hp zero hlt prior mid live big
  by_cases low : p<d*CertNormalized.digitLo d
  · by_cases eq : d=3
    · have lo24 : p<24 := by
        have L : d*CertNormalized.digitLo d=24 := by rw [eq]; decide
        rwa [L] at low
      have ss : s<64*p := by simpa only [tailStart,if_pos eq,if_neg (Nat.not_le_of_gt lo24),Nat.not_le] using big
      cases eq
      exact terLow rfl (tp rfl) lo24 zero hlt prior mid live ss
    · have ss : s<24*p := by simpa only [tailStart,if_neg eq,Nat.not_le] using big
      exact otherLow (by omega) hi hp low hlt prior mid live ss
  · have terSize (e : d=3) : s≤13*p := by
      have L : d*CertNormalized.digitLo d=24 := by rw [e]; decide
      have H : 24≤p := by omega
      have small : s<12*p := by simpa only [tailStart,if_pos e,if_pos H,Nat.not_le] using big
      omega
    have otherSize (e : d≠3) : s<24*p := by simpa only [tailStart,if_neg e,Nat.not_le] using big
    have pred : x-1+1=x := by omega
    have done' := Compact.normalized_step (y:=x-1) hd hi (by omega : 3≤k) prior hlt zero
      (Nat.le_of_not_gt low) mid len (by rw [pred]; exact bounds) (by omega) (by omega)
      (by rw [pred]; exact Nat.lt_of_not_ge far) terSize otherSize
    simpa only [pred] using done'

/-- Every arity above three, parameterized only by its own finite third-block
input, the large-minimum comparison and the finite small-arity root theorem. -/
theorem nonternary_at (tail : Tail) (other : OtherLow) {d k : Nat} (hd : 4≤d)
    (third : Triple.BoundedThirdAt d hd) (hk : 0<k) :
    ColumnExtremality d (by omega) (evenTree d k (by omega) hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases cherry : k≤2*d
    · exact Cherry.finite_cherry_extremality (by omega) hk cherry
    have prior : EarlierColumns d (by omega) k := fun i hi lt=>ih i lt hi
    apply column_of_evenJoins (by omega) hk prior
    apply evenJoins_of_numericAt (by omega) (by omega)
    by_cases base : k≤3*d
    · exact Triple.numeric_third_at hd third (by omega) base prior
    by_cases outer : 12≤d
    · exact Outer.numeric_outer outer (by omega) prior
    exact middle_at tail other (by omega) (by omega) (fun e=>False.elim (by omega))
      (by omega) (fun e=>False.elim (by omega)) prior

/-- All size and arity case boundaries are discharged in this theorem. The
arguments are the precisely quantified residual inputs. -/
theorem all_source (base : Triple.BoundedThird) (terBase : TernaryBase) (tail : Tail)
    (low3 : TernaryLow) (lowOther : OtherLow) : FiniteExtremality := by
  intro d n k hd hk _ host valid size
  subst n
  by_cases binary : d=2
  · subst d; exact BinaryInput.binary_extremality host valid k hk
  have hd3 : 3≤d := by omega
  have hall (k : Nat) (hk : 0<k) : ColumnExtremality d hd (evenTree d k hd hk) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases outer : 12≤d
      · exact Outer.source_outer_of_bounded base outer hk
      by_cases small3 : d=3 ∧ k≤15
      · obtain ⟨rfl,b⟩ := small3
        exact terBase k hk b
      by_cases low : k≤3*d
      · have four : 4≤d := by
          by_cases e : d=3
          · exact False.elim (small3 ⟨e,by omega⟩)
          · omega
        exact Triple.finite_third_of_bounded base four hk low
      have prior : EarlierColumns d hd k := fun j hj lt=>ih j lt hj
      apply column_of_evenJoins hd hk prior
      apply evenJoins_of_numericAt hd (by omega)
      exact middle_at tail lowOther hd3 (by omega) (fun _=>low3) (by omega) (fun e=>by
        exact Nat.lt_of_not_ge (fun bad=>small3 ⟨e,bad⟩)) prior
  simpa only [sourceColumn_positive d hd _ _ (positive_leaves valid)] using hall k hk host valid

end Dary.Root.Coverage
