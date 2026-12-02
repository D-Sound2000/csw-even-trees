import Dary.ProfileEquations

namespace Dary.Profile

/-- Repeated identical target states produce a binomial choice of host
positions. There is no factorial from labeling indistinguishable branches. -/
theorem marks_replicate (n j a b : Nat) :
    marks (List.replicate n (a,b)) j = n.choose j * a^(n-j) * b^j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ n ih =>
    rw [List.replicate_succ]
    cases j with
    | zero =>
      simp [ih, Nat.pow_succ, Nat.mul_comm]
    | succ j =>
      simp only [marks_cons_succ, ih, Nat.choose_succ_succ]
      by_cases eq : j = n
      · subst j
        simp [Nat.pow_succ, Nat.mul_comm]
      by_cases beyond : n < j
      · have h2 : n < j + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt beyond, Nat.choose_eq_zero_of_lt h2]
      have he : n-j = (n-(j+1))+1 := by omega
      have he' : n+1-(j+1) = (n-(j+1))+1 := by omega
      rw [he, he', Nat.pow_succ a, Nat.pow_succ b]
      ring1

/-- Replacing both child profiles by the same value counts all b-mark
subsets of d slots with the same product: d choose b is the multiplicity. -/
theorem marks_homogeneous_center (d b f g : Nat) :
    marks (List.replicate d (f,g)) b = d.choose b * f^(d-b) * g^b :=
  marks_replicate d b f g

end Dary.Profile
