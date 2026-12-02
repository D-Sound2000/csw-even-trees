import Dary.LeafThirdNear
import Dary.LeafThirdSmall

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def BoundedThirdAt (d : Nat) (dl : 4≤d) : Prop :=
  ∀ (b s x : Nat), d≤60 → 1≤b → b≤d → 2≤s → s≤29 →
    d<x → s+2≤x → x≤2*s+3 → ∀ (mid : List Nat), mid.length+2=d →
    (∀ v∈mid,s≤v) → RootGain d (by omega) b s x mid

def BoundedThird : Prop :=
  ∀ (d b s x : Nat) (dl : 4≤d), d≤60 → 1≤b → b≤d → 2≤s → s≤29 →
    d<x → s+2≤x → x≤2*s+3 → ∀ (mid : List Nat), mid.length+2=d →
    (∀ v∈mid,s≤v) → RootGain d (by omega) b s x mid

/-- Every third-block root is settled by a single bounded certificate and
the proved three-star estimates. This induction step includes every residue,
including b=d, and every bounded-degree host root after padding. -/
theorem numeric_third_at {d k : Nat} (hd : 4≤d) (bound : BoundedThirdAt d hd)
    (klo : 2*d<k) (khi : k≤3*d) (prior : EarlierColumns d (by omega) k) :
    NumericAt d (show 2≤d by omega) k := by
  let b := k-2*d
  have hb : 1≤b := by dsimp [b];omega
  have bd : b≤d := by dsimp [b];omega
  have kb : k=2*d+b := by dsimp [b];omega
  have qr : k/d=2 ∨ k/d=3 := by
    by_cases h : b=d
    · have he : k=d*3+0 := by rw [kb,h];ring1
      exact Or.inr (he ▸ (quotient_remainder d 3 0 (by omega) (by omega)).1)
    · have he : k=d*2+b := by rw [kb];ring1
      exact Or.inl (he ▸ (quotient_remainder d 2 b (by omega) (by omega)).1)
  apply numeric_at_of_extreme_step (by omega) (by omega)
  intro s x mid len gap hboth _ _
  have hmin := fun t ht => (hboth t ht).1
  by_cases heavysmall : s<k/d
  · exact Or.inl (FarRoot.vacant_dominated (by omega) (by omega) _ heavysmall)
  have hs : 2≤s := by omega
  by_cases far : 2*(s+2)≤x
  · apply FarRoot.far_step (by omega) (by omega) prior (by omega) (by omega) mid len hmin (by omega) gap
    let D:=d-1
    have hD : 3≤D := by dsimp [D];omega
    rcases qr with hp | hp
    · rw [hp]
      change D*3*(s+2)+x ≤ D*2*x
      have h₁ := Nat.mul_le_mul_left (2*D-1) far
      have h₂ := Nat.mul_le_mul_right (s+2) (show 3*D≤2*(2*D-1) by omega)
      have hfac : (2*D-1)+1=2*D := by omega
      have h₃ := congrArg (·*x) hfac
      nlinarith only [h₁,h₂,h₃]
    · rw [hp]
      change D*4*(s+3)+x ≤ D*3*x
      have h₁ := Nat.mul_le_mul_left (3*D-1) far
      have h₂ := Nat.mul_le_mul_right s (show 4*D+2≤2*(3*D-1) by omega)
      have hfac : (3*D-1)+1=3*D := by omega
      have h₃ := congrArg (·*x) hfac
      have h₄ : 2 ≤ s := hs
      have h₅ := congrArg (·*s) hfac
      nlinarith only [h₁,h₂,h₃,h₄,h₅]
  have hx : x≤2*s+3 := by omega
  right
  rw [kb]
  apply source_transfer_of_gain (by omega) bd mid len
  by_cases big : 30≤s
  · exact large_transfer hd hb bd big gap hx mid len hmin
  by_cases star : x≤d
  · exact small_star_gain hd hb hs gap star mid
  exact bound b s x (by omega) hb bd hs (by omega) (by omega) gap hx mid len hmin

theorem numeric_third_of_bounded (bound : BoundedThird) {d k : Nat} (hd : 4≤d)
    (klo : 2*d<k) (khi : k≤3*d) (prior : EarlierColumns d (by omega) k) :
    NumericAt d (show 2≤d by omega) k :=
  numeric_third_at hd (fun b s x=>bound d b s x hd) klo khi prior

theorem finite_third_of_bounded (check : BoundedThird) {d k : Nat} (hd : 4≤d) (hk : 0<k)
    (hkd : k≤3*d) : ColumnExtremality d (by omega) (evenTree d k (by omega) hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k≤2*d
    · exact Cherry.finite_cherry_extremality (by omega) hk h
    have prior : EarlierColumns d (by omega) k := fun j hj hjk => ih j hjk hj (by omega)
    exact column_of_evenJoins (by omega) hk prior (evenJoins_of_numericAt (by omega) (by omega)
      (numeric_third_of_bounded check hd (by omega) hkd prior))

end Dary.Root.Triple
