import CSW.TableFacts
import CSW.CloneGrowth
import CSW.LeafOperations
import CSW.GapBounds
import CSW.TargetInduction

namespace CSW

theorem balanced_recurrence (s n : Nat) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    F s n = F s (n/2) + F s ((n+1)/2) + Minors.crossing F s n := by
  rw [F_step]
  have halves : n-n/2=(n+1)/2 := by omega
  have width : s-s/2=(s+1)/2 := by omega
  have h0 : ¬(s=0 ∨ n=0) := by omega
  simp only [Certificate.step, if_neg h0, if_neg (show s≠1 by omega),
    if_neg (show n≠1 by omega), halves, width, Minors.crossing]
  by_cases par : s%2=0
  · have eq : (s+1)/2=s/2 := by omega
    simp [par, eq]
  · have neq : s/2 ≠ (s+1)/2 := by omega
    simp [par, neq, Nat.add_assoc]

theorem gap_of_seed {j n : Nat} (certificate : Certificate.HalfGap F j n) :
    Growth.Rate.le Growth.half (Growth.gap F j n) := by
  let A := F j n * F (j+1) (n+1)
  let B := F (j+1) n * F j (n+1)
  obtain ⟨apos,h⟩ := certificate
  change 0 < A at apos
  have rev : F j (n+1)*F (j+1) n = B := Nat.mul_comm _ _
  rw [rev] at h
  change 2*n*B+A ≤ 2*n*A at h
  change 1*max A 1 ≤ n*(A-B)*2
  rw [Nat.one_mul, Nat.max_eq_left apos, show n*(A-B)*2=2*n*(A-B) by ac_rfl, Nat.mul_sub]
  omega

theorem base_columns (H : Nat) (smaller : ∀ s, 1≤s → s≤H → Exchange.Optimal s)
    (j n : Nat) (hj : 1≤j) (hc : j≤7) (jH : j<H) (hjn : j+1≤n) :
    Growth.Rate.le Growth.half (Growth.gap F j n) := by
  by_cases large : 2*j*j ≤ n
  · apply Growth.high_host_half_gap F j n hj large
    · exact Nat.mul_pos (F_positive j n hj (by omega)) (F_positive (j+1) (n+1) (by omega) (by omega))
    · exact deletion_average j n hj (smaller j hj (by omega))
    · apply clone_lower_growth (j+1) n (by omega) (by omega)
      intro t ht
      have h := smaller (j+1) (by omega) (by omega) t
      change count (j+1) t ≤ F (j+1) (leaves t) at h
      simpa only [ht] using h
  · have h2 : 2≤j := by
      by_cases e : j=1
      · subst j; omega
      · omega
    exact gap_of_seed (seed_certificate j n h2 hc (by omega) (by omega))

/-- This intermediate assembly isolates the remaining restoration estimate.
The published conjecture is the conclusion of the unconditional final theorem. -/
theorem conjecture_of_restoration
    (restore : ∀ H, (∀ s, 1≤s → s≤H → Exchange.Optimal s) →
      ∀ j n, 8≤j → j<H → 2*j-2≤n → 0 < (Growth.gap F (j/2) (n/2)).num →
      Growth.Rate.le (Growth.gap (Minors.crossing F) j n)
        (Growth.Rate.add (Growth.gap F j n) (Growth.loss j))) :
    CSWConjecture1 := by
  apply Exchange.conjecture_of_minor_step
  intro k _ smaller
  let H := Exchange.hi k
  have adj := Growth.adjacent_of_transfer F H F_zero_of_lt F_positive balanced_recurrence
    (base_columns H smaller) (by
      intro j n hj jH hn hp
      exact Growth.Rate.trans (Growth.crossing_gap F j n hj hn F_positive hp)
        (restore H smaller j n hj jH hn hp))
  intro i h u v hi ih hH _ uv
  exact Minors.arbitrary_minors F H F_zero_of_lt F_positive adj hi ih hH uv

#print axioms base_columns
#print axioms conjecture_of_restoration

end CSW
