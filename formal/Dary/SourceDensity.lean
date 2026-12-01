import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Order.Bounds.Defs
import Dary.LeafSize
import Dary.TreeEven
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Basic

namespace Dary

/-- Density of a fixed pattern in a host, on the domain where the pattern fits. -/
noncomputable def leafDensity (pattern host : Tree) : ℚ :=
  (copies pattern host : ℚ) / ((leaves host).choose (leaves pattern) : ℚ)

/-- All densities attainable on a fixed number of leaves in the bounded-degree class. -/
def attainable (d n : Nat) (pattern : Tree) : Set ℚ :=
  {q | ∃ host : Tree, Arity d host ∧ leaves host=n ∧ q=leafDensity pattern host}

/-- The even host attains the maximum density, with equality permitted for other hosts. -/
def PaperDensityExtremality : Prop :=
  ∀ (d k n : Nat) (hd : 2 ≤ d) (hk : 0 < k) (hkn : k ≤ n),
    IsGreatest (attainable d n (evenTree d k hd hk))
      (leafDensity (evenTree d k hd hk) (evenTree d n hd (by omega)))

theorem finiteExtremality_iff_paperDensity : FiniteExtremality ↔ PaperDensityExtremality := by
  constructor
  · intro theoremCount d k n hd hk hkn
    let E := evenTree d n hd (show 0<n by omega)
    constructor
    · exact ⟨E,arity_evenTree _ _ _ _,leaves_evenTree _ _ _ _,rfl⟩
    · rintro q ⟨host,valid,size,rfl⟩
      have h := theoremCount d n k hd hk hkn host valid size
      have den : (0:ℚ)<n.choose k := by exact_mod_cast Nat.choose_pos hkn
      simp only [leafDensity, size, leaves_evenTree]
      apply (div_le_div_iff_of_pos_right den).mpr
      exact_mod_cast h
  · intro theoremDensity d n k hd hk hkn host valid size
    have attainableHost :
        leafDensity (evenTree d k hd hk) host ∈ attainable d n (evenTree d k hd hk) :=
      ⟨host,valid,size,rfl⟩
    have h := (theoremDensity d k n hd hk hkn).2 attainableHost
    simp only [leafDensity,size,leaves_evenTree] at h
    have den : (0:ℚ)<n.choose k := by exact_mod_cast Nat.choose_pos hkn
    exact_mod_cast (div_le_div_iff_of_pos_right den).mp h

theorem counts_outside_density_domain {d k n : Nat} (hd : 2≤d) (hn : 0<n) (h : n<k)
    (host : Tree) (size : leaves host=n) :
    copies (evenTree d k hd (by omega)) host=0 ∧
    copies (evenTree d k hd (by omega)) (evenTree d n hd hn)=0 := by
  constructor <;> apply copies_eq_zero_of_lt <;> simpa only [leaves_evenTree,size] using h

end Dary
