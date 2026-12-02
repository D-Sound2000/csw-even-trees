import Dary.CarryAlgebra
import Dary.ProfileMultiplicity

namespace Dary.Carry

/-- Degree c after the other d−1 slots are held fixed and one slot assumes
    weights s,t. Written on the equal host with n = d−1 remaining slots. -/
def oneSlot (n c : ℕ) (f g s t : ℚ) : ℚ :=
  match c with
  | 0 => s * f^n
  | j+1 =>
    s*((n.choose (j+1):ℚ)*f^(n-(j+1))*g^(j+1)) +
    t*((n.choose j:ℚ)*f^(n-j)*g^j)

/-- This expression agrees with literal position marking on the list of d
    slots. The other d−1 can have zero weights. -/
theorem oneSlot_eq_marks (n c f g s t : ℕ) :
    oneSlot n c f g s t =
      (Profile.marks ((s,t)::List.replicate n (f,g)) c : ℚ) := by
  cases c with
  | zero => simp [oneSlot, Profile.marks_replicate]
  | succ j => simp [oneSlot, Profile.marks_replicate]

theorem crossing_eq_marks (d c f g : ℕ) :
    crossing d c f g = (Profile.marks (List.replicate d (f,g)) c : ℚ) := by
  simp [crossing, Profile.marks_replicate]

/-- Typed-slot incidence identities turn the rational average into the exact
    coefficient of a distinguished slot. -/
theorem crossingIncrement_eq_oneSlot (n c : ℕ) (f g s t : ℚ) :
    crossingIncrement (n+1) c f g s t = oneSlot n c f g s t := by
  have den : (0:ℚ) < n+1 := by exact_mod_cast Nat.zero_lt_succ n
  unfold crossingIncrement slotIncrements
  rw [div_mul_eq_mul_div, Nat.cast_add_one]
  apply (div_eq_iff den.ne').mpr
  cases c with
  | zero =>
    simp [oneSlot]
    ring1
  | succ j =>
    have lowNat := Nat.choose_mul_succ_eq n (j+1)
    have highNat := Nat.succ_mul_choose_eq n j
    have low : (n.choose (j+1):ℚ)*(n+1) =
        ((n+1).choose (j+1):ℚ)*(↑(n+1-(j+1)) : ℚ) := by exact_mod_cast lowNat
    have high : (n+1 : ℚ)*(n.choose j:ℚ) =
        ((n+1).choose (j+1):ℚ)*(j+1) := by exact_mod_cast highNat
    simp only [oneSlot, Nat.succ_sub_succ_eq_sub, Nat.cast_add_one] at *
    have e : n-j-1 = n-(j+1) := by omega
    rw [e]
    have hl := congrArg (fun a : ℚ => a*f^(n-(j+1))*g^(j+1)*s) low
    have hh := congrArg (fun a : ℚ => a*f^(n-j)*g^j*t) high
    simp only [Nat.add_one_sub_one, Nat.sub_zero] at *
    linarith only [hl, hh]

theorem crossing_eq_oneSlot (n c : ℕ) (f g : ℚ) :
    crossing (n+1) c f g = oneSlot n c f g f g := by
  cases c with
  | zero => simp [crossing, oneSlot, pow_succ, mul_comm]
  | succ j =>
    by_cases h : j < n
    · have hn : n-j = n-(j+1)+1 := by omega
      simp only [crossing, oneSlot, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      rw [hn, pow_succ f, pow_succ g]
      ring1
    · by_cases h' : j = n
      · subst j
        simp [crossing, oneSlot, Nat.choose_eq_zero_of_lt, pow_succ, mul_comm]
      · have h₁ : n < j := by omega
        have h₂ : n+1 < j+1 := by omega
        simp [crossing, oneSlot, Nat.choose_eq_zero_of_lt h₁,
          Nat.choose_eq_zero_of_lt h₂, Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]

theorem oneSlot_sub (n c : ℕ) (f g a b x y : ℚ) :
    oneSlot n c f g (a-x) (b-y) = oneSlot n c f g a b - oneSlot n c f g x y := by
  cases c <;> simp only [oneSlot] <;> ring1

theorem profWindow_eq_oneSlot (n c : ℕ) (f g : Window) :
    profWindow (n+1) c f g =
      ⟨oneSlot n c f.now g.now f.prev g.prev, oneSlot n c f.now g.now f.now g.now,
        oneSlot n c f.now g.now f.next g.next⟩ := by
  unfold profWindow
  rw [crossing_eq_oneSlot, crossingIncrement_eq_oneSlot, crossingIncrement_eq_oneSlot]
  unfold Window.back Window.fwd
  rw [oneSlot_sub, oneSlot_sub]
  congr 1 <;> ring1

end Dary.Carry
