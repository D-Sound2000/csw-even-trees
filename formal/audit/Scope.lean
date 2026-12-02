import Dary.Binary
import Dary.LeafStar
import Dary.RootFar
import Dary.RootFactorial
import Dary.RootTelescope

open Dary

/-- Compare source-level counts, with every position carrying its full path and
shape equality forgetting the order of children. -/
private abbrev OriginalAt (d k : Nat) (hd : 2 ≤ d) (hk : 0 < k) : Prop :=
  ∀ (n : Nat) (hkn : k ≤ n) (host : Tree), Arity d host → leaves host = n →
    copies (evenTree d k hd hk) host ≤ copies (evenTree d k hd hk)
      (evenTree d n hd (by omega))

theorem Audit.source_binary (k : Nat) (hk : 0 < k) : OriginalAt 2 k (by decide) hk := by
  intro n _ host valid leaves_eq
  subst n
  exact BinaryInput.binary_extremality host valid k hk

theorem Audit.source_stars (d k : Nat) (hd : 2≤d) (hk : 0<k) (star : k≤d) :
    OriginalAt d k hd hk := by
  intro n _ host valid leaves_eq
  subst n
  have positive := Root.positive_leaves valid
  exact (sourceColumn_positive d hd (evenTree d k hd hk) (leaves host) positive) ▸
    (Root.Star.finite_star_extremality hd hk star host valid)

#print axioms Audit.source_binary
#print axioms Audit.source_stars
#print axioms Dary.Root.finiteExtremality_of_numeric_steps
#print axioms Dary.Root.numeric_at_of_extreme_step
#print axioms Dary.Root.FarRoot.far_step
#print axioms Dary.Root.DirectLow.certified_even_transfer
#print axioms Dary.Root.Factorial.factorial_profile
#print axioms Dary.Root.Telescope.mixed_pay
