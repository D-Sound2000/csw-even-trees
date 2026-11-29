import CSW.Counting
import CSW.Conformance
import CSW.Certificate

namespace CSW

theorem F_zero_pattern (n : Nat) : F 0 n = 0 := by
  unfold F
  split
  · exact count_zero _
  · rfl

theorem F_zero_of_lt (s n : Nat) (h : n < s) : F s n = 0 := by
  by_cases hn : 0 < n
  · have hs : 0 < s := by omega
    rw [balanced_count_pos hn, count_pos hs]
    apply Subsets.copies_eq_zero_of_lt
    simpa only [leaves_evenTree] using h
  · have : n = 0 := by omega
    subst n
    exact zero_host s

/-- The semantic count derived by counting distinct subsets obeys the certified recurrence. -/
theorem F_step (s n : Nat) : F s n = Certificate.step F s n := by
  by_cases h : s = 0 ∨ n = 0
  · rcases h with hl | hr
    · subst s; simp [Certificate.step, F_zero_pattern]
    · subst n; simp [Certificate.step, zero_host]
  by_cases hs : s = 1
  · subst s
    have hn0 : n ≠ 0 := by omega
    simp [Certificate.step, hn0, F_singleton_pattern]
  by_cases hn : n = 1
  · subst n; simp [Certificate.step, h, hs, F_singleton_host]
  have hp : 0 < s/2 := by omega
  have hn2 : 2 ≤ n := by omega
  by_cases e : s/2 = s - s/2
  · have he : 2*(s/2) = s := by omega
    have m := F_split_even_pattern (s/2) n hp hn2
    rw [he] at m
    simpa only [Certificate.step, if_neg h, if_neg hs, if_neg hn, if_pos e,
      Nat.add_zero, ← e] using m
  · have he : 2*(s/2)+1 = s := by omega
    have q : s - s/2 = s/2+1 := by omega
    have m := F_split_odd_pattern (s/2) n hp hn2
    rw [he] at m
    simpa only [Certificate.step, if_neg h, if_neg hs, if_neg hn, if_neg e, q, if_neg (show s/2 ≠ s/2 + 1 by omega)] using m

theorem seed_certificate (j n : Nat) (hj : 2 ≤ j) (hj' : j ≤ 7)
    (hjn : j ≤ n) (hn : n < 2*j*j) : Certificate.HalfGap F j n :=
  Certificate.certified_half_gap F_step j n hj hj' hjn hn

private def combined (s a b : Nat) :=
  let p := s/2
  let q := s-p
  F s a + F s b + F p a * F q b + (if p=q then 0 else F q a*F p b)

private theorem F_combined (s n : Nat) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    F s n = combined s (n/2) (n-n/2) := by
  rw [F_step]
  simp only [Certificate.step, if_neg (show ¬(s=0 ∨ n=0) by omega),
    if_neg (show s ≠ 1 by omega), if_neg (show n ≠ 1 by omega), combined]

private theorem combined_mono (s a b c d : Nat)
    (left : ∀ t, F t a ≤ F t c) (right : ∀ t, F t b ≤ F t d) :
    combined s a b ≤ combined s c d := by
  unfold combined
  dsimp only
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (left s) (right s)) (Nat.mul_le_mul (left _) (right _))
  · split
    · exact Nat.le_refl _
    · exact Nat.mul_le_mul (left _) (right _)

theorem F_mono_succ (n : Nat) : ∀ s, F s n ≤ F s (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s
    by_cases h0 : n = 0
    · subst n; simp only [zero_host, Nat.zero_le]
    by_cases hs0 : s = 0
    · subst s; simp only [F_zero_pattern, Nat.le_refl]
    by_cases hs : s = 1
    · subst s; simp only [F_singleton_pattern]; omega
    by_cases hn : n = 1
    · subst n; simp [F_singleton_host, hs]
    have sn : 2 ≤ s := by omega
    rw [F_combined s n sn (by omega), F_combined s (n+1) sn (by omega)]
    have c : ∀ a b, a<n → a≤b → b≤a+1 → ∀ t, F t a ≤ F t b := by
      intro a b an ab ba t
      rcases Nat.eq_or_lt_of_le ab with h | h
      · rw [h]; exact Nat.le_refl _
      · have e : b = a+1 := by omega
        rw [e]; exact ih a an t
    exact combined_mono _ _ _ _ _ (c _ _ (by omega) (by omega) (by omega))
      (c _ _ (by omega) (by omega) (by omega))

theorem F_mono (s a b : Nat) (hab : a ≤ b) : F s a ≤ F s b := by
  induction b with
  | zero =>
    have h : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b+1
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (F_mono_succ b s)

theorem F_diagonal (n : Nat) (hn : 0 < n) : F n n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n=1
    · subst n; exact F_singleton_pattern 1
    have h2 : 2 ≤ n := by omega
    have aSmall : n/2 < n := by omega
    have bSmall : n-n/2 < n := by omega
    have ai := ih (n/2) aSmall (by omega)
    have bi := ih (n-n/2) bSmall (by omega)
    rw [F_combined n n h2 h2]
    unfold combined
    dsimp only
    rw [F_zero_of_lt n _ aSmall,F_zero_of_lt n _ bSmall,ai,bi]
    by_cases h : n/2 = n-n/2
    · rw [if_pos h]
    · have z : F (n-n/2) (n/2)=0 := F_zero_of_lt _ _ (by omega)
      simp [h,z]

theorem F_positive (s n : Nat) (hs : 0<s) (hsn : s≤n) : 0<F s n := by
  have h := F_mono s s n hsn
  rw [F_diagonal s hs] at h
  omega

#print axioms seed_certificate
#print axioms F_positive
#print axioms F_mono

end CSW
