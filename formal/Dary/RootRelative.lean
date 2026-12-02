import Dary.RootMultiscale
import Dary.CertLow

namespace Dary.Root.Scale
open Profile FarRoot

/-- Mass outside the large branch supplies the absorption budget. The
crossing comparison is required only for the two extremal rates of the
adjacent widths, including the boundary where the small high count is zero. -/
theorem relative_growth {d k s y q : Nat} (hd : 3≤d) (hk : 2≤k)
    (prior : EarlierColumns d (by omega) k) (hlt : k/d+1<k)
    (mid : List Nat) (qs : q≤s+mid.sum) (hs : k/d≤s) (gap : s+1≤y)
    (ineq : let C:=evenCount d (by omega)
      (q+1)*C (k/d) s*C (k/d+1) (y+1)≤q*C (k/d) (s+1)*C (k/d+1) y) :
    partitionScore d (by omega) k (s::(y+1)::mid)≤evenCount d (by omega) k (s::(y+1)::mid).sum ∨
    partitionScore d (by omega) k (s::(y+1)::mid)≤partitionScore d (by omega) k ((s+1)::y::mid) := by
  let C:=evenCount d (by omega)
  let p:=k/d
  apply relative_step (by omega) hk mid qs (by omega) _ (Carry.evenCount_payment hd hk)
  intro h i hmem imem
  change (q+1)*(C h s*C i (y+1))≤q*(C h (s+1)*C i y)
  by_cases zero : C h s=0
  · simp [zero]
  have hp (a v : Nat) (ha : a≤v) : 0<(C a v:ℚ) := by
    exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) a v).mpr ha
  have ph := hp p s hs
  have py := hp (p+1) y (by dsimp [p]; omega)
  have hh : h≤s := (Carry.evenCount_positive_iff (by omega : 2≤d) h s).mp (Nat.pos_of_ne_zero zero)
  have pi := hp i y (by dsimp [p] at *; omega)
  have compare : ((q:ℚ)+1)*growth C (p+1) y≤(q:ℚ)*growth C p s := by
    unfold growth
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ py ph]
    have ht : ((q:ℚ)+1)*(C p s:ℚ)*(C (p+1) (y+1):ℚ)≤(q:ℚ)*(C p (s+1):ℚ)*(C (p+1) y:ℚ) := by exact_mod_cast ineq
    linarith only [ht]
  have low : growth C p s≤growth C h s := by
    rcases hmem with eq|eq
    · rw [eq]
    · rw [eq] at hh ⊢
      exact growth_ordered hd prior hlt hh
  have high : growth C i y≤growth C (p+1) y := by
    rcases imem with eq|eq
    · rw [eq]; exact growth_ordered hd prior hlt (by omega)
    · rw [eq]
  have imp := ((mul_le_mul_of_nonneg_left high (show (0:ℚ)≤q+1 by positivity)).trans compare).trans
    (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
  unfold growth at imp
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ pi (hp h s hh)] at imp
  have out : ((q:ℚ)+1)*((C h s:ℚ)*(C i (y+1):ℚ))≤(q:ℚ)*((C h (s+1):ℚ)*(C i y:ℚ)) := by linarith only [imp]
  exact_mod_cast out

theorem outer_mass {s : Nat} (mid : List Nat) (h : ∀ a∈mid,s≤a) {d : Nat} (len : mid.length+2=d) :
    (d-1)*s≤s+mid.sum := by
  have bound := min_sum s mid h
  rw [show d-1=mid.length+1 by omega,Nat.succ_mul]
  omega

theorem low_growth_step {d k s x : Nat} (hd : 3≤d) (hk : 2≤k)
    (prior : EarlierColumns d (by omega) k) (hlt : k/d+1<k) (mid : List Nat)
    (len : mid.length+2=d) (mins : ∀ a∈mid,s≤a) (hs : k/d≤s) (gap : s+2≤x)
    (cert : CertLow.growth (evenCount d (by omega)) d (k/d) s s x) :
    partitionScore d (by omega) k (s::x::mid)≤evenCount d (by omega) k (s::x::mid).sum ∨
    partitionScore d (by omega) k (s::x::mid)≤partitionScore d (by omega) k ((s+1)::(x-1)::mid) := by
  cases x with
  | zero => omega
  | succ y =>
    exact relative_growth hd hk prior hlt mid (outer_mass mid mins len) hs (by omega) cert

end Dary.Root.Scale
