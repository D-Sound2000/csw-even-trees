import Dary.BinaryInput
import Dary.RootNumeric

namespace Dary.BinaryInput

open Root Profile

private abbrev F := evenCount 2 (by decide)

private theorem score_even (s a b : Nat) :
    partitionScore 2 (by decide) (2*s) [a,b] =
      F (2*s) a + F (2*s) b + F s a * F s b := by
  simp [partitionScore, F, Nat.mul_div_cancel_left, Nat.mul_mod_right]

private theorem score_odd (s a b : Nat) :
    partitionScore 2 (by decide) (2*s+1) [a,b] =
      F (2*s+1) a + F (2*s+1) b + F s a * F (s+1) b + F (s+1) a * F s b := by
  have h : (2*s+1)/2 = s := by omega
  have h' : (2*s+1)%2 = 1 := by omega
  simp [partitionScore, F, h, h']
  omega

private theorem centered (k n : Nat) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : 2 < n) :
    F k n = partitionScore 2 (by decide) k [n/2,n-n/2] := by
  unfold F
  rw [evenCount_rec 2 (by decide) hk hkn hn]
  by_cases h : n%2=0
  · have hu : n-n/2 = n/2 := by omega
    simp [balancedStep, partitionScore, F, h, hu, two_mul]
  · have h1 : n%2=1 := by omega
    have hu : n-n/2 = n/2+1 := by omega
    simp [balancedStep, partitionScore, F, h1, hu]

/-- The width-zero conventions differ. Positive widths agree on every host size. -/
theorem profile_eq_binary (n k : Nat) (hk : 0 < k) : F k n = CSW.F k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h1 : k = 1
    · subst k
      exact (evenCount_one 2 (by decide) n).trans (CSW.F_singleton_pattern n).symm
    by_cases hn : n < k
    · exact (evenCount_past 2 (by decide) hn).trans (CSW.F_zero_of_lt k n hn).symm
    have hk2 : 2 ≤ k := by omega
    by_cases h2 : n ≤ 2
    · have hn2 : n = 2 := by omega
      have he : k = 2 := by omega
      subst k; subst n
      unfold F
      rw [evenCount_star (d := 2) (k := 2) (n := 2) (by decide) (by decide) (by decide) (by decide),
        CSW.F_split_even_pattern 1 2 (by decide) (by decide)]
      simp [CSW.F_singleton_host]
    have hlo := ih (n/2) (by omega)
    have hhi := ih (n-n/2) (by omega)
    let s := k/2
    have hs : 0 < s := by dsimp [s]; omega
    rw [centered _ _ hk2 (by omega) (by omega)]
    by_cases h : k%2=0
    · have he : k = 2*s := by dsimp [s]; omega
      rw [he, score_even, CSW.F_split_even_pattern _ _ hs (by omega), hlo _ (by omega),
        hhi _ (by omega), hlo _ hs, hhi _ hs]
    · have he : k = 2*s+1 := by dsimp [s]; omega
      rw [he, score_odd, CSW.F_split_odd_pattern _ _ hs (by omega), hlo _ (by omega),
        hhi _ (by omega), hlo _ hs, hhi _ (by omega), hlo _ (by omega), hhi _ hs]

theorem numeric_binary : NumericCriterion 2 (by decide) := by
  intro xs hlen hpos k hk hkn
  obtain ⟨a,b,rfl⟩ : ∃ a b : Nat, xs = [a,b] := by
    cases xs with
    | nil => simp at hlen
    | cons a tail =>
      cases tail with
      | nil => simp at hlen
      | cons b rest =>
        have hr : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
        subst rest
        exact ⟨a,b,rfl⟩
  have ha : 0 < a := by
    cases a with
    | zero =>
      cases b <;> simp [positives] at hpos
    | succ => omega
  have hb : 0 < b := by
    cases b with
    | zero => simp [positives, ha] at hpos
    | succ => omega
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hkn ⊢
  let s := k/2
  have hs : 0 < s := by dsimp [s]; omega
  change partitionScore 2 _ k [a,b] ≤ F k (a+b)
  by_cases h : k%2=0
  · have he : k = 2*s := by dsimp [s]; omega
    rw [he] at hkn ⊢
    rw [score_even, profile_eq_binary _ _ (by omega), profile_eq_binary _ _ (by omega),
      profile_eq_binary _ _ hs, profile_eq_binary _ _ hs, profile_eq_binary _ _ (by omega)]
    exact even_partition s a b hs ha hb hkn
  · have he : k = 2*s+1 := by dsimp [s]; omega
    rw [he] at hkn ⊢
    rw [score_odd, profile_eq_binary _ _ (by omega), profile_eq_binary _ _ (by omega),
      profile_eq_binary _ _ hs, profile_eq_binary _ _ (by omega), profile_eq_binary _ _ (by omega),
      profile_eq_binary _ _ hs, profile_eq_binary _ _ (by omega)]
    exact odd_partition s a b hs ha hb hkn

/-- The binary case on the d-ary development's actual leaf subsets. -/
theorem binary_extremality : HostExtremality 2 (by decide) :=
  host_of_partition (partition_of_numeric numeric_binary)

end Dary.BinaryInput
