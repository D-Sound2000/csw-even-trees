import CSW.Minors

/-!
# Uniform propagation of the adjacent growth gap

All fractions here represent nonnegative quantities. Comparison is cross
multiplication in `Nat`. The gap uses the positive part of the determinant.
A strictly positive lower bound therefore proves the signed comparison.
-/

namespace CSW.Growth

structure Rate where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace Rate

def le (x y : Rate) : Prop := x.num * y.den ≤ y.num * x.den

def add (x y : Rate) : Rate :=
  ⟨x.num*y.den + y.num*x.den, x.den*y.den, Nat.mul_pos x.den_pos y.den_pos⟩

theorem trans {x y z : Rate} (xy : le x y) (yz : le y z) : le x z := by
  apply Nat.le_of_mul_le_mul_left (c := y.den) _ y.den_pos
  calc
    y.den * (x.num * z.den) = z.den * (x.num * y.den) := by ac_rfl
    _ ≤ z.den * (y.num * x.den) := Nat.mul_le_mul_left _ xy
    _ = x.den * (y.num * z.den) := by ac_rfl
    _ ≤ x.den * (z.num * y.den) := Nat.mul_le_mul_left _ yz
    _ = y.den * (z.num * x.den) := by ac_rfl

theorem cancel_add_right {x y z : Rate} (h : le (add x z) (add y z)) : le x y := by
  have h' : x.num*y.den*(z.den*z.den) + z.num*z.den*(x.den*y.den) ≤
      y.num*x.den*(z.den*z.den) + z.num*z.den*(x.den*y.den) := by
    simpa only [le, add, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact (Nat.mul_le_mul_right_iff (Nat.mul_pos z.den_pos z.den_pos)).mp
    (Nat.le_of_add_le_add_right h')

theorem positive_of_le {x y : Rate} (hx : 0 < x.num) (h : le x y) : 0 < y.num := by
  have hprod := Nat.mul_pos hx y.den_pos
  unfold le at h
  by_cases hz : y.num = 0
  · rw [hz, Nat.zero_mul] at h
    omega
  · omega

end Rate

private theorem powPos (j : Nat) : 0 < 2^j := Nat.pow_pos (by decide) (n := j)

/-- Magnitude `14*j / 2^j` of the transfer error. -/
def loss (j : Nat) : Rate := ⟨14*j, 2^j, powPos j⟩

/-- The induction keeps `15/254` plus `loss(j)/127` in every column at least eight. -/
def reserve (j : Nat) : Rate :=
  ⟨15*2^j + 28*j, 254*2^j, Nat.mul_pos (by decide) (powPos j)⟩

def half : Rate := ⟨1, 2, by decide⟩

def required (j : Nat) : Rate := if j ≤ 7 then half else reserve j

private theorem required_pos (j : Nat) : 0 < (required j).num := by
  unfold required
  split
  · decide
  · change 0 < 15*2^j + 28*j
    have := powPos j
    omega

/-- At column eight the loss is `7/16`, and subsequent columns cost at most this much. -/
theorem loss_peak (j : Nat) (hj : 8 ≤ j) : 32*j ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 7
    · subst j
      decide
    · have prev := ih (by omega)
      rw [Nat.pow_succ]
      omega

/-- A halving predecessor at least eight has at least 128 times the loss
of either of its two possible successors. Denominators are cleared. -/
theorem loss_doubling (j : Nat) (hp : 8 ≤ j/2) : 128*j*2^(j/2) ≤ (j/2)*2^j := by
  let p := j/2
  change 128*j*2^p ≤ p*2^j
  have hP : 256 ≤ 2^p := Nat.pow_le_pow_right (n := 2) (by decide) hp
  have hmult : 256*p ≤ p*2^p := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p hP
  have eo : j = p+p ∨ j = p+p+1 := by dsimp [p]; omega
  rcases eo with he | ho
  · calc
      128*j*2^p = (256*p)*2^p := by rw [he]; congr 1; omega
      _ ≤ (p*2^p)*2^p := Nat.mul_le_mul_right _ hmult
      _ = p*2^j := by rw [he, Nat.pow_add]; ac_rfl
  · have hodd : 128*j ≤ (p*2^p)*2 := by have : 8 ≤ p := hp; omega
    calc
      128*j*2^p ≤ ((p*2^p)*2)*2^p := Nat.mul_le_mul_right _ hodd
      _ = p*2^j := by rw [ho, Nat.pow_add_one, Nat.pow_add]; ac_rfl

private theorem reserve_spent (j : Nat) (x : Rate) :
    Rate.le (Rate.add (reserve j) (loss j)) x ↔
      (15*2^j + 3584*j)*x.den ≤ x.num*(254*2^j) := by
  let P := 2^j
  change ((15*P + 28*j)*P + (14*j)*(254*P))*x.den ≤ x.num*((254*P)*P) ↔ _
  have hid : (15*P + 28*j)*P + (14*j)*(254*P) = (15*P + 3584*j)*P := by
    rw [Nat.add_mul, Nat.add_mul, show 3584 = 28 + 14*254 from rfl, Nat.add_mul, Nat.add_mul]
    ac_rfl
  rw [hid]
  have l : (15*P + 3584*j)*P*x.den = ((15*P+3584*j)*x.den)*P := by ac_rfl
  have r : x.num*((254*P)*P) = (x.num*(254*P))*P := by ac_rfl
  rw [l, r]
  exact Nat.mul_le_mul_right_iff (powPos j)

private theorem first_spend (j : Nat) (hj : 8 ≤ j) :
    Rate.le (Rate.add (reserve j) (loss j)) half := by
  apply (reserve_spent j half).mpr
  change (15*2^j+3584*j)*2 ≤ 1*(254*2^j)
  have h := loss_peak j hj
  omega

private theorem later_spend (j : Nat) (hp : 8 ≤ j/2) :
    Rate.le (Rate.add (reserve j) (loss j)) (reserve (j/2)) := by
  apply (reserve_spent j (reserve (j/2))).mpr
  let p := j/2
  let P := 2^p
  let J := 2^j
  change (15*J + 3584*j)*(254*P) ≤ (15*P+28*p)*(254*J)
  have step : 128*j*P ≤ p*J := loss_doubling j hp
  calc
    (15*J + 3584*j)*(254*P) = (15*254)*(J*P) + (28*254)*(128*j*P) := by
      rw [Nat.add_mul, show 3584 = 28*128 from rfl]; ac_rfl
    _ ≤ (15*254)*(J*P) + (28*254)*(p*J) := Nat.add_le_add_left (Nat.mul_le_mul_left _ step) _
    _ = (15*P+28*p)*(254*J) := by rw [Nat.add_mul]; ac_rfl

/-- The abstract gap propagation theorem. A transfer is needed only after
the predecessor is known positive; the induction proves this before each use. -/
theorem uniform (Q : Nat → Nat → Rate) (H : Nat)
    (base : ∀ j n, 1 ≤ j → j ≤ 7 → j < H → j+1 ≤ n → Rate.le half (Q j n))
    (transfer : ∀ j n, 8 ≤ j → j < H → 2*j-2 ≤ n → 0 < (Q (j/2) (n/2)).num →
      Rate.le (Q (j/2) (n/2)) (Rate.add (Q j n) (loss j))) :
    ∀ j n, 1 ≤ j → j < H → j+1 ≤ n → 2*j-2 ≤ n → Rate.le (required j) (Q j n) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro n hj jH jn hn
    by_cases small : j ≤ 7
    · simpa only [required, if_pos small] using base j n hj small jH jn
    · have prev := ih (j/2) (by omega) (n/2) (by omega) (by omega) (by omega) (by omega)
      have trans := transfer j n (by omega) jH hn (Rate.positive_of_le (required_pos _) prev)
      have budget : Rate.le (Rate.add (reserve j) (loss j)) (required (j/2)) := by
        by_cases hp : j/2 ≤ 7
        · simpa only [required, if_pos hp] using first_spend j (by omega)
        · simpa only [required, if_neg hp] using later_spend j (by omega)
      simpa only [required, if_neg small] using
        Rate.cancel_add_right (Rate.trans (Rate.trans budget prev) trans)

/-- Every step of the halving chain retains at least `15/254`. -/
theorem uniform_floor (Q : Nat → Nat → Rate) (H : Nat)
    (base : ∀ j n, 1 ≤ j → j ≤ 7 → j < H → j+1 ≤ n → Rate.le half (Q j n))
    (transfer : ∀ j n, 8 ≤ j → j < H → 2*j-2 ≤ n → 0 < (Q (j/2) (n/2)).num →
      Rate.le (Q (j/2) (n/2)) (Rate.add (Q j n) (loss j)))
    (j n : Nat) (hj : 1 ≤ j) (jH : j < H) (jn : j+1 ≤ n) (hn : 2*j-2 ≤ n) :
    Rate.le ⟨15, 254, by decide⟩ (Q j n) := by
  apply Rate.trans _ (uniform Q H base transfer j n hj jH jn hn)
  unfold required
  split
  · change 15*2 ≤ 1*254
    decide
  · change 15*(254*2^j) ≤ (15*2^j + 28*j)*254
    rw [Nat.add_mul, show 15*(254*2^j) = (15*2^j)*254 by ac_rfl]
    omega

/-- The normalized gap, with natural subtraction clipping a negative value
to zero and a denominator of one on empty support. Strict positivity detects
precisely the sign needed on the supported domain. -/
def gap (F : Nat → Nat → Nat) (j n : Nat) : Rate :=
  let A := F j n * F (j+1) (n+1)
  let B := F (j+1) n * F j (n+1)
  ⟨n*(A-B), max A 1, by omega⟩

theorem positive_adjacent_of_gap (F : Nat → Nat → Nat) (j n : Nat)
    (h : 0 < (gap F j n).num) : Minors.PositiveAdjacent F j n := by
  change 0 < n*(F j n * F (j+1) (n+1) - F (j+1) n * F j (n+1)) at h
  unfold Minors.PositiveAdjacent
  by_cases hpos : F (j+1) n * F j (n+1) < F j n * F (j+1) (n+1)
  · exact hpos
  · have z : F j n * F (j+1) (n+1) - F (j+1) n * F j (n+1) = 0 := by omega
    rw [z, Nat.mul_zero] at h
    omega

/-- Completing the arithmetic transfer and the small-column base suffices
for every supported adjacent minor, including all rows outside the transfer domain. -/
theorem adjacent_of_transfer (F : Nat → Nat → Nat) (H : Nat)
    (zero : ∀ s n, n < s → F s n = 0)
    (support : ∀ s n, 0 < s → s ≤ n → 0 < F s n)
    (recurrence : ∀ s n, 2 ≤ s → 2 ≤ n → F s n =
      F s (n/2) + F s ((n+1)/2) + Minors.crossing F s n)
    (base : ∀ j n, 1 ≤ j → j ≤ 7 → j < H → j+1 ≤ n → Rate.le half (gap F j n))
    (transfer : ∀ j n, 8 ≤ j → j < H → 2*j-2 ≤ n → 0 < (gap F (j/2) (n/2)).num →
      Rate.le (gap F (j/2) (n/2)) (Rate.add (gap F j n) (loss j))) :
    ∀ j n, 1 ≤ j → j < H → j ≤ n → Minors.PositiveAdjacent F j n := by
  apply Minors.all_adjacent_of_large F H zero support recurrence
  intro j n hj jH hn large
  exact positive_adjacent_of_gap F j n (Rate.positive_of_le (required_pos j)
    (uniform (gap F) H base transfer j n hj jH hn large))

#print axioms loss_doubling
#print axioms uniform
#print axioms uniform_floor
#print axioms adjacent_of_transfer

end CSW.Growth
