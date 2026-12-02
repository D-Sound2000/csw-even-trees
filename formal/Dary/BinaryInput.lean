import Mathlib.Data.Nat.Choose.Basic
import CSW.Theorem

namespace Dary.BinaryInput

theorem even_partition (s a b : Nat) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hsize : 2*s ≤ a+b) :
    CSW.F (2*s) a + CSW.F (2*s) b + CSW.F s a * CSW.F s b ≤ CSW.F (2*s) (a+b) := by
  let l := CSW.evenTree a ha
  let r := CSW.evenTree b hb
  have hn : 2*s ≤ CSW.leaves (.fork l r) := by
    simpa only [CSW.leaves,l,r,CSW.leaves_evenTree] using hsize
  have h := CSW.source_iff_count.mp CSW.finite_even_tree_extremality (2*s)
    (.fork l r) (by omega) hn
  rw [CSW.count_fork_even s hs] at h
  simpa only [l,r,CSW.leaves,CSW.leaves_evenTree,← CSW.balanced_count_pos ha,
    ← CSW.balanced_count_pos hb] using h

theorem odd_partition (s a b : Nat) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hsize : 2*s+1 ≤ a+b) :
    CSW.F (2*s+1) a + CSW.F (2*s+1) b + CSW.F s a * CSW.F (s+1) b +
      CSW.F (s+1) a * CSW.F s b ≤ CSW.F (2*s+1) (a+b) := by
  let l := CSW.evenTree a ha
  let r := CSW.evenTree b hb
  have hn : 2*s+1 ≤ CSW.leaves (.fork l r) := by
    simpa only [CSW.leaves,l,r,CSW.leaves_evenTree] using hsize
  have h := CSW.source_iff_count.mp CSW.finite_even_tree_extremality (2*s+1)
    (.fork l r) (by omega) hn
  rw [CSW.count_fork_odd s hs] at h
  simpa only [l,r,CSW.leaves,CSW.leaves_evenTree,← CSW.balanced_count_pos ha,
    ← CSW.balanced_count_pos hb] using h

/-- Uniqueness on positive pattern widths. The CSW table is zero at width zero
and the d-ary padding convention is one; neither convention appears here. -/
theorem agree_positive (f : Nat → Nat → Nat)
    (empty : ∀ k, 0 < k → f k 0 = 0)
    (singleton : ∀ n, f 1 n = n)
    (leaf : ∀ k, 0 < k → f k 1 = if k = 1 then 1 else 0)
    (even : ∀ s n, 0 < s → 2 ≤ n →
      f (2*s) n = f (2*s) (n/2) + f (2*s) (n-n/2) + f s (n/2)*f s (n-n/2))
    (odd : ∀ s n, 0 < s → 2 ≤ n →
      f (2*s+1) n = f (2*s+1) (n/2) + f (2*s+1) (n-n/2) +
        f s (n/2)*f (s+1) (n-n/2) + f (s+1) (n/2)*f s (n-n/2)) :
    ∀ n k, 0 < k → f k n = CSW.F k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    by_cases h0 : n = 0
    · subst n
      rw [empty k hk,CSW.zero_host]
    by_cases h1 : n = 1
    · subst n
      rw [leaf k hk,CSW.F_singleton_host]
    by_cases one : k = 1
    · subst k
      rw [singleton,CSW.F_singleton_pattern]
    have hn : 2 ≤ n := by omega
    let s := k/2
    have hs : 0 < s := by dsimp [s]; omega
    have li := ih (n/2) (by omega)
    have ri := ih (n-n/2) (by omega)
    by_cases parity : k%2=0
    · have form : k=2*s := by dsimp [s]; omega
      rw [form,even s n hs hn,CSW.F_split_even_pattern s n hs hn,
        li (2*s) (by omega),ri (2*s) (by omega),li s hs,ri s hs]
    · have form : k=2*s+1 := by dsimp [s]; omega
      rw [form,odd s n hs hn,CSW.F_split_odd_pattern s n hs hn,
        li (2*s+1) (by omega),ri (2*s+1) (by omega),li s hs,ri s hs,
        li (s+1) (by omega),ri (s+1) (by omega)]

end Dary.BinaryInput
