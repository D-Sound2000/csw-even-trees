import Dary.RootOuter
import Dary.SourceDensity

open Dary

theorem Audit.cofinite (d k n : Nat) (hd : 61≤d) (hk : 1≤k) (_ : k≤n)
    (T : Tree) (valid : Arity d T) (size : leaves T=n) :
    copies (evenTree d k (by omega) hk) T ≤
      copies (evenTree d k (by omega) hk) (evenTree d n (by omega) (by omega)) := by
  subst n
  exact Root.Outer.cofinite_source hd T valid k hk

#print axioms Audit.cofinite
#print axioms Dary.Root.Telescope.amplified_transfer
#print axioms Dary.Root.Scale.compact_error
#print axioms Dary.finiteExtremality_iff_paperDensity
