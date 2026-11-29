import Init

/-!
# Minor comparisons for the balanced-host count table

`F s n` counts pattern width `s` in a host of size `n`. Strict comparisons
are written without subtraction, so no information is lost at zero.
-/

namespace CSW.Minors

/-- The strict adjacent minor of columns `j,j+1` and rows `n,n+1`. -/
def PositiveAdjacent (F : Nat → Nat → Nat) (j n : Nat) : Prop :=
  F (j+1) n * F j (n+1) < F j n * F (j+1) (n+1)

/-- The root-crossing term of the balanced recurrence. The odd case has
both assignments of the target branches to the two distinct host branches. -/
def crossing (F : Nat → Nat → Nat) (j n : Nat) : Nat :=
  let p := j / 2
  let q := (j+1) / 2
  let a := n / 2
  let b := (n+1) / 2
  if j % 2 = 0 then F p a * F p b
  else F p a * F q b + F q a * F p b

private theorem parityRep (t : Nat) : ∃ b, t = 2*b ∨ t = 2*b+1 := by
  exact ⟨t/2, by omega⟩

private theorem halfEven (b : Nat) : (2*b)/2 = b := by omega
private theorem halfOdd (b : Nat) : (2*b+1)/2 = b := by omega
private theorem halfNext (b : Nat) : (2*b+1+1)/2 = b+1 := by omega
private theorem evenMod (b : Nat) : (2*b)%2 = 0 := by omega
private theorem oddMod (b : Nat) : (2*b+1)%2 = 1 := by omega
private theorem nextEven (b : Nat) : 2*b+1+1 = 2*(b+1) := by omega

private theorem cellEE (F : Nat → Nat → Nat) (p b : Nat) :
    crossing F (2*p) (2*b) = F p b * F p b := by
  simp [crossing, halfEven, halfOdd, evenMod]

private theorem cellEO (F : Nat → Nat → Nat) (p b : Nat) :
    crossing F (2*p) (2*b+1) = F p b * F p (b+1) := by
  simp [crossing, halfEven, halfOdd, halfNext, evenMod]

private theorem cellOE (F : Nat → Nat → Nat) (p b : Nat) :
    crossing F (2*p+1) (2*b) = F p b * F (p+1) b + F (p+1) b * F p b := by
  simp [crossing, halfEven, halfOdd, halfNext, oddMod]

private theorem cellOO (F : Nat → Nat → Nat) (p b : Nat) :
    crossing F (2*p+1) (2*b+1) = F p b * F (p+1) (b+1) + F (p+1) b * F p (b+1) := by
  simp [crossing, halfEven, halfOdd, halfNext, oddMod]

local macro "minor_normalize" : tactic =>
  `(tactic| simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at *)

/-- Each crossing-only minor lifts the child minor multiplied by a square.
The common product on the two sides accounts for the other orientation. -/
theorem crossing_adjacent_positive (F : Nat → Nat → Nat) (j n : Nat)
    (hj : 2 ≤ j) (hn : j+1 ≤ n)
    (support : ∀ s t, 0 < s → s ≤ t → 0 < F s t)
    (child : PositiveAdjacent F (j/2) (n/2)) : PositiveAdjacent (crossing F) j n := by
  rcases parityRep j with ⟨p, rfl | rfl⟩ <;> rcases parityRep n with ⟨b, rfl | rfl⟩
  all_goals simp only [PositiveAdjacent, halfEven, halfOdd] at child
  all_goals simp only [PositiveAdjacent, nextEven, cellEE, cellEO, cellOE, cellOO]
  · have hp := support p b (by omega) (by omega)
    have h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left child (Nat.mul_pos hp hp))
      ((F p b * F p b) * (F (p+1) b * F p (b+1)))
    minor_normalize
    exact h
  · have hp := support p (b+1) (by omega) (by omega)
    have h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left child (Nat.mul_pos hp hp))
      ((F p (b+1) * F p (b+1)) * (F p b * F (p+1) (b+1)))
    minor_normalize
    exact h
  · have hp := support (p+1) b (by omega) (by omega)
    have h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left child (Nat.mul_pos hp hp))
      ((F (p+1) b * F (p+1) b) * (F p b * F (p+1) (b+1)))
    minor_normalize
    exact h
  · have hp := support (p+1) (b+1) (by omega) (by omega)
    have h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left child (Nat.mul_pos hp hp))
      ((F (p+1) (b+1) * F (p+1) (b+1)) * (F (p+1) b * F p (b+1)))
    minor_normalize
    exact h

/-- Unsigned polynomial form of the four crossing-minor factorizations.
The factor is the square of one of the four child-table entries. -/
theorem crossing_factor (F : Nat → Nat → Nat) (j n : Nat) :
    let p := j/2; let m := n/2; let T := F ((j+1)/2) ((n+1)/2)
    crossing F j n * crossing F (j+1) (n+1) + (T*T)*(F (p+1) m * F p (m+1)) =
      crossing F (j+1) n * crossing F j (n+1) + (T*T)*(F p m * F (p+1) (m+1)) := by
  rcases parityRep j with ⟨p, rfl | rfl⟩ <;> rcases parityRep n with ⟨b, rfl | rfl⟩
  all_goals dsimp only
  all_goals simp only [nextEven, halfEven, halfOdd, halfNext, cellEE, cellEO, cellOE, cellOO]
  all_goals simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The ideal gap denominator is at most twice the child gap denominator
multiplied by the same square. Equality holds in two of the four parity cases. -/
theorem crossing_product_bound (F : Nat → Nat → Nat) (j n : Nat)
    (h : F (j/2+1) (n/2) * F (j/2) (n/2+1) ≤ F (j/2) (n/2) * F (j/2+1) (n/2+1)) :
    let p := j/2; let m := n/2; let T := F ((j+1)/2) ((n+1)/2)
    crossing F j n * crossing F (j+1) (n+1) ≤ 2*(T*T)*(F p m * F (p+1) (m+1)) := by
  rcases parityRep j with ⟨p, rfl | rfl⟩ <;> rcases parityRep n with ⟨b, rfl | rfl⟩
  all_goals dsimp only
  all_goals simp only [halfEven, halfOdd] at h
  all_goals simp only [nextEven, halfEven, halfOdd, halfNext, cellEE, cellEO, cellOE, cellOO]
  all_goals simp only [Nat.two_mul, Nat.mul_two]
  all_goals simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · have hh := Nat.mul_le_mul_left (F p b * F p b) (Nat.add_le_add_left h (F p b * F (p+1) (b+1)))
    minor_normalize
    exact hh
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · have hh := Nat.mul_le_mul_left (F (p+1) (b+1) * F (p+1) (b+1))
      (Nat.add_le_add_left h (F p b * F (p+1) (b+1)))
    minor_normalize
    exact hh

/-- Below the large-host range, both within-child counts vanish in all four
cells. The child determinant sits on a supported row, possibly its diagonal. -/
theorem all_adjacent_of_large (F : Nat → Nat → Nat) (H : Nat)
    (zero : ∀ s n, n < s → F s n = 0)
    (support : ∀ s n, 0 < s → s ≤ n → 0 < F s n)
    (recurrence : ∀ s n, 2 ≤ s → 2 ≤ n →
      F s n = F s (n/2) + F s ((n+1)/2) + crossing F s n)
    (large : ∀ j n, 1 ≤ j → j < H → j+1 ≤ n → 2*j-2 ≤ n → PositiveAdjacent F j n) :
    ∀ j n, 1 ≤ j → j < H → j ≤ n → PositiveAdjacent F j n := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro n hj jH jn
    by_cases diag : n = j
    · subst n
      simp only [PositiveAdjacent, zero (j+1) j (by omega), Nat.zero_mul]
      exact Nat.mul_pos (support j j hj (by omega)) (support (j+1) (j+1) (by omega) (by omega))
    by_cases big : 2*j-2 ≤ n
    · exact large j n hj jH (by omega) big
    have pure : ∀ s t, j ≤ s → n ≤ t → t ≤ n+1 → F s t = crossing F s t := by
      intro s t hjs hnt htn
      rw [recurrence s t (by omega) (by omega), zero s (t/2) (by omega),
        zero s ((t+1)/2) (by omega), Nat.zero_add]
    have p := crossing_adjacent_positive F j n (by omega) (by omega) support
      (ih (j/2) (by omega) (n/2) (by omega) (by omega) (by omega))
    unfold PositiveAdjacent at p ⊢
    rw [pure (j+1) n (by omega) (by omega) (by omega),
        pure j (n+1) (by omega) (by omega) (by omega),
        pure j n (by omega) (by omega) (by omega),
        pure (j+1) (n+1) (by omega) (by omega) (by omega)]
    exact p

private theorem ratio_trans {a b c A B C : Nat} (hb : 0 < b)
    (ab : b*A ≤ a*B) (bc : c*B ≤ b*C) : c*A ≤ a*C := by
  apply Nat.le_of_mul_le_mul_left (c := b) _ hb
  calc
    b*(c*A) = c*(b*A) := by ac_rfl
    _ ≤ c*(a*B) := Nat.mul_le_mul_left c ab
    _ = a*(c*B) := by ac_rfl
    _ ≤ a*(b*C) := Nat.mul_le_mul_left a bc
    _ = b*(a*C) := by ac_rfl

private theorem ratio_interval (d e : Nat → Nat) (a b : Nat) (hab : a ≤ b)
    (positive : ∀ t, a ≤ t → t ≤ b → 0 < d t)
    (adj : ∀ t, a ≤ t → t < b → d (t+1)*e t ≤ d t*e (t+1)) : d b*e a ≤ d a*e b := by
  induction b with
  | zero =>
    have hzero : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ t ih =>
    by_cases hat : a ≤ t
    · exact ratio_trans (positive t hat (by omega))
        (ih hat (fun i ai it => positive i ai (by omega)) (fun i ai it => adj i ai (by omega)))
        (adj t hat (by omega))
    · have : a = t+1 := by omega
      subst a
      exact Nat.le_refl _

/-- Consecutive positive minors on supported rows imply the weak inequality
for arbitrary columns and rows. The zero cases require no cancellation. -/
theorem arbitrary_minors (F : Nat → Nat → Nat) (H : Nat)
    (zero : ∀ s n, n < s → F s n = 0)
    (support : ∀ s n, 0 < s → s ≤ n → 0 < F s n)
    (adj : ∀ j n, 1 ≤ j → j < H → j ≤ n → PositiveAdjacent F j n)
    {i h u v : Nat} (hi : 1 ≤ i) (ih : i ≤ h) (hH : h ≤ H) (uv : u ≤ v) :
    F h u * F i v ≤ F i u * F h v := by
  by_cases hu : h ≤ u
  · apply ratio_interval (fun s => F s u) (fun s => F s v) i h ih
    · intro s is sh
      exact support s u (by omega) (by omega)
    · intro s is sh
      have rows := ratio_interval (F s) (F (s+1)) u v uv
        (fun n un _ => support s n (by omega) (by omega)) (by
          intro n un nv
          have localMinor := Nat.le_of_lt (adj s n (by omega) (by omega) (by omega))
          simpa only [PositiveAdjacent, Nat.mul_comm] using localMinor)
      simpa only [Nat.mul_comm] using rows
  · simp [zero h u (by omega)]

#print axioms crossing_factor
#print axioms crossing_product_bound
#print axioms crossing_adjacent_positive
#print axioms all_adjacent_of_large
#print axioms arbitrary_minors

end CSW.Minors
