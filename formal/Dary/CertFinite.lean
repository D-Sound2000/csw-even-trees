import Dary.CertClipNormalizedAll
import Dary.CertClipLowAll
import Dary.CertEdgeAll

namespace Dary.CertFiniteOrder

private theorem first_le_digit {d : Nat} (lo : 3 ≤ d) (hi : d ≤ 11) :
    first d ≤ CertNormalized.digitLo d := by
  by_cases eq : d=3
  · subst d; decide
  simp only [first,if_neg eq,CertNormalized.digitLo]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
  omega

/-- The normalized finite alternatives throughout both archived terminal
bands (ternary and 4≤d≤11), with no assumed order or numerical oracle. -/
theorem normalized_choices {d j s x : Nat} (dlo : 3 ≤ d) (dhi : d ≤ 11)
    (jl : CertNormalized.digitLo d ≤ j) (jh : j < d*CertNormalized.digitLo d)
    (sl : j ≤ s) (sh : s < CertNormalized.rowStop d j) (xl : s ≤ x) (xh : x ≤ Terminal.top d j s) :
    terminalChoice (Profile.evenCount d (by omega)) d j s x := by
  have hd : 2 ≤ d := by omega
  have ord := all_ordered dlo dhi (le_trans (first_le_digit dlo dhi) jl) jh
  have corner := CertNormalized.Clipped.degrees d dlo (by omega) j jl jh hd s sl sh x xl xh
  exact (choice_full hd sh xh).mp (choice_of_corner hd xl (normalized_order ord) corner)

/-- The precise 4≤d≤11 cell predicate of the original normalized checker at
each of its 1,570,051 points. Every finite sign and order premise is discharged. -/
theorem normalized_cells {d j s x : Nat} (dlo : 4 ≤ d) (dhi : d ≤ 11)
    (jl : CertNormalized.digitLo d ≤ j) (jh : j < d*CertNormalized.digitLo d)
    (sl : j ≤ s) (sh : s < CertNormalized.rowStop d j) (xl : s ≤ x) (xh : x ≤ Terminal.top d j s) :
    Terminal.cell (Profile.evenCount d (by omega)) d j s x = true := by
  have hd : 2 ≤ d := by omega
  have dl : 3 ≤ d := by omega
  have ord := all_ordered dl dhi (le_trans (first_le_digit dl dhi) jl) jh
  have corner := CertNormalized.Clipped.degrees d dl (by omega) j jl jh hd s sl sh x xl xh
  rw [← terminal_full hd sh xh]
  exact CertNormalized.cell_of_corner dlo (normalized_order ord) xl corner

/-- The 2,097,278 bounded parent-scale cells all pass at least one of the
finite comparison tests. The last alternative proves the direct transfer test
at every possible residue for the individual exceptional pair. -/
theorem low_cells {d p s x : Nat} (dlo : 4 ≤ d) (dhi : d ≤ 11)
    (pl : 3 ≤ p) (ph : p < d*CertNormalized.digitLo d)
    (sl : p ≤ s) (sh : s < 24*p) (xl : s+2 ≤ x) (xh : x ≤ CertLow.top d p s) :
    lowCell (Profile.evenCount d (by omega)) d p s x := by
  have hd : 2 ≤ d := by omega
  have pstart : first d ≤ p := by simpa [first, show d≠3 by omega] using pl
  have ord := all_ordered (by omega) dhi pstart ph
  have corner := CertLow.Clipped.degrees d dlo (by omega) p pl ph hd s sl sh x xl xh
  exact (low_full hd sh xh).mp (CertLow.pointwise_of_corner dlo (by omega) xl ord corner)

end Dary.CertFiniteOrder
