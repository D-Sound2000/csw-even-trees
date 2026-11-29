import Init

/-!
The exchange in Section 2 of the proof. A profile gives the number of
induced copies of each target size. The algebra works on arbitrary natural
profiles, so zero entries require no exceptions or division.
-/

namespace CSW.Exchange

abbrev Profile := Nat → Nat

def lo (s : Nat) : Nat := s / 2
def hi (s : Nat) : Nat := s - s / 2

/-- Sum over distinct orders of the two widths. A tie contributes once. -/
def orientations (p q : Nat) (term : Nat → Nat → Nat) : Nat :=
  if p = q then term p q else term p q + term q p

theorem orientations_mono (p q : Nat) {f g : Nat → Nat → Nat}
    (hpq : f p q ≤ g p q) (hqp : f q p ≤ g q p) :
    orientations p q f ≤ orientations p q g := by
  unfold orientations
  split
  · exact hpq
  · exact Nat.add_le_add hpq hqp

def cross (s : Nat) (U V : Profile) : Nat :=
  orientations (lo s) (hi s) fun p q => U p * V q

/-- This expression is used only at sizes at least two. -/
def join (U V : Profile) (s : Nat) : Nat :=
  U s + V s + cross s U V

theorem cross_comm (s : Nat) (U V : Profile) : cross s U V = cross s V U := by
  by_cases h : lo s = hi s <;>
    simp [cross, orientations, h, Nat.mul_comm, Nat.add_comm]

theorem join_comm (s : Nat) (U V : Profile) : join U V s = join V U s := by
  rw [join, join, cross_comm s U V, Nat.add_comm (U s) (V s)]

theorem join_mono {s : Nat} {U V U' V' : Profile}
    (hu : U s ≤ U' s) (hv : V s ≤ V' s)
    (hul : U (lo s) ≤ U' (lo s)) (huh : U (hi s) ≤ U' (hi s))
    (hvl : V (lo s) ≤ V' (lo s)) (hvh : V (hi s) ≤ V' (hi s)) :
    join U V s ≤ join U' V' s :=
  Nat.add_le_add (Nat.add_le_add hu hv)
    (orientations_mono _ _ (Nat.mul_le_mul hul hvh) (Nat.mul_le_mul huh hvl))

/-- Nondecreasing entries and nonnegative minors for one pair of hosts. -/
structure Compatible (U V : Profile) (H : Nat) : Prop where
  mono : ∀ i, 1 ≤ i → i ≤ H → U i ≤ V i
  minor : ∀ i h, 1 ≤ i → i ≤ h → h ≤ H → U h * V i ≤ U i * V h

private theorem rearrange {u U v V : Nat} (hu : u ≤ U) (hv : v ≤ V) :
    U * v + u * V ≤ U * V + u * v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hv
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Contributions having a singleton occupied grandchild of width h, and
exactly two occupied grandchildren on the other side, of combined width g. -/
def triple (h g : Nat) (A B C D : Profile) : Nat :=
  (A h + B h) * cross g C D + cross g A B * (C h + D h)

private def tripleOld (h i j : Nat) (A B C D : Profile) : Nat :=
  (A i * C h * B j + A h * C i * D j) +
  (B i * D h * A j + B h * D i * C j)

private def tripleNew (h i j : Nat) (A B C D : Profile) : Nat :=
  (A i * C h * D j + A h * C i * B j) +
  (B i * D h * C j + B h * D i * A j)

/-- Positive polynomial equalities can be checked by distribution and
associativity/commutativity alone. -/
local macro "nat_poly" : tactic =>
  `(tactic| simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm])

private theorem triple_old_eq (h g : Nat) (A B C D : Profile) :
    triple h g A B C D = orientations (lo g) (hi g) (fun i j => tripleOld h i j A B C D) := by
  by_cases hg : lo g = hi g <;>
    simp only [triple, cross, orientations, tripleOld, hg, if_true, if_false, if_pos, if_neg] <;> nat_poly

private theorem triple_new_eq (h g : Nat) (A B C D : Profile) :
    triple h g A D B C = orientations (lo g) (hi g) (fun i j => tripleNew h i j A B C D) := by
  by_cases hg : lo g = hi g <;>
    simp only [triple, cross, orientations, tripleNew, hg, if_true, if_false, if_pos, if_neg] <;> nat_poly

private theorem triple_term_le {H h i j : Nat} {A B C D : Profile}
    (hac : Compatible A C H) (hbd : Compatible B D H)
    (hi : 1 ≤ i) (hih : i ≤ h) (hh : h ≤ H) (hj : 1 ≤ j) (hjH : j ≤ H) :
    tripleOld h i j A B C D ≤ tripleNew h i j A B C D :=
  Nat.add_le_add
    (rearrange (hac.minor i h hi hih hh) (hbd.mono j hj hjH))
    (rearrange (hbd.minor i h hi hih hh) (hac.mono j hj hjH))

theorem triple_le {H h g : Nat} {A B C D : Profile}
    (hac : Compatible A C H) (hbd : Compatible B D H)
    (hg : 2 ≤ g) (hgh : g ≤ h + 1) (hh : h ≤ H) :
    triple h g A B C D ≤ triple h g A D B C := by
  rw [triple_old_eq, triple_new_eq]
  apply orientations_mono <;> apply triple_term_le hac hbd <;> (first | assumption | (simp only [lo, hi] at * <;> omega))

/-- Four occupied grandchildren. -/
def four (k : Nat) (A B C D : Profile) : Nat :=
  cross k (fun s => cross s A B) (fun s => cross s C D)

/-- The sole residue class with a nonconstant four-grandchild contribution.
It allows one small and one large width in each pair. -/
theorem mixed_four_le {xa xb xc xd ya yb yc yd : Nat}
    (hac : ya * xc ≤ xa * yc) (hbd : yb * xd ≤ xb * yd) :
    (xa * yb + ya * xb) * (xc * yd + yc * xd) ≤
    (xa * yd + ya * xd) * (xb * yc + yb * xc) := by
  have h := rearrange hac hbd
  have h' := Nat.add_le_add_right h (xa * yb * xc * yd + ya * xb * yc * xd)
  simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

private theorem four_even_even (d : Nat) (A B C D : Profile) :
    four (4*d) A B C D = four (4*d) A D B C := by
  have h₁ : lo (4*d) = 2*d := by unfold lo; omega
  have h₂ : hi (4*d) = 2*d := by unfold hi; omega
  have h₃ : lo (2*d) = d := by unfold lo; omega
  have h₄ : hi (2*d) = d := by unfold hi; omega
  simp only [four, cross, h₁, h₂, h₃, h₄, orientations, if_true, if_false, if_pos rfl]
  nat_poly

private theorem four_even_odd (d : Nat) (A B C D : Profile) :
    four (4*d+1) A B C D = four (4*d+1) A D B C := by
  have h₁ : lo (4*d+1) = 2*d := by unfold lo; omega
  have h₂ : hi (4*d+1) = 2*d+1 := by unfold hi; omega
  have h₃ : lo (2*d) = d := by unfold lo; omega
  have h₄ : hi (2*d) = d := by unfold hi; omega
  have h₅ : lo (2*d+1) = d := by unfold lo; omega
  have h₆ : hi (2*d+1) = d+1 := by unfold hi; omega
  have ha : 2*d ≠ 2*d+1 := by omega
  have hb : d ≠ d+1 := by omega
  simp only [four, cross, h₁, h₂, h₃, h₄, h₅, h₆, orientations,
    if_true, if_false, if_pos rfl, if_neg ha, if_neg hb]
  nat_poly

private theorem four_odd_even {d H : Nat} {A B C D : Profile}
    (hac : Compatible A C H) (hbd : Compatible B D H)
    (hd : 1 ≤ d) (hdH : d+1 ≤ H) :
    four (4*d+2) A B C D ≤ four (4*d+2) A D B C := by
  have h₁ : lo (4*d+2) = 2*d+1 := by unfold lo; omega
  have h₂ : hi (4*d+2) = 2*d+1 := by unfold hi; omega
  have h₃ : lo (2*d+1) = d := by unfold lo; omega
  have h₄ : hi (2*d+1) = d+1 := by unfold hi; omega
  have hne : d ≠ d+1 := by omega
  simp only [four, cross, h₁, h₂, h₃, h₄, orientations, if_true, if_false, if_pos rfl, if_neg hne]
  exact mixed_four_le (hac.minor d (d+1) hd (by omega) hdH)
    (hbd.minor d (d+1) hd (by omega) hdH)

private theorem four_odd_odd (d : Nat) (A B C D : Profile) :
    four (4*d+3) A B C D = four (4*d+3) A D B C := by
  have h₁ : lo (4*d+3) = 2*d+1 := by unfold lo; omega
  have h₂ : hi (4*d+3) = 2*d+2 := by unfold hi; omega
  have h₃ : lo (2*d+1) = d := by unfold lo; omega
  have h₄ : hi (2*d+1) = d+1 := by unfold hi; omega
  have h₅ : lo (2*d+2) = d+1 := by unfold lo; omega
  have h₆ : hi (2*d+2) = d+1 := by unfold hi; omega
  have ha : 2*d+1 ≠ 2*d+2 := by omega
  have hb : d ≠ d+1 := by omega
  simp only [four, cross, h₁, h₂, h₃, h₄, h₅, h₆, orientations,
    if_true, if_false, if_pos rfl, if_neg ha, if_neg hb]
  nat_poly

theorem four_le {k H : Nat} {A B C D : Profile}
    (hk : 4 ≤ k) (hH : hi k ≤ H)
    (hac : Compatible A C H) (hbd : Compatible B D H) :
    four k A B C D ≤ four k A D B C := by
  let d := k / 4
  have cases4 : k = 4*d ∨ k = 4*d+1 ∨ k = 4*d+2 ∨ k = 4*d+3 := by dsimp [d]; omega
  rcases cases4 with h | h | h | h
  · rw [h, four_even_even d A B C D]
    exact Nat.le_refl _
  · rw [h, four_even_odd d A B C D]
    exact Nat.le_refl _
  · rw [h]
    apply four_odd_even hac hbd
    · omega
    · unfold hi at hH
      omega
  · rw [h, four_odd_odd d A B C D]
    exact Nat.le_refl _

/-- Contributions occupying at most two grandchildren. -/
def oneTwo (k : Nat) (A B C D : Profile) : Nat :=
  A k + B k + C k + D k + cross k A B + cross k A C +
  cross k A D + cross k B C + cross k B D + cross k C D

private theorem oneTwo_switch (k : Nat) (A B C D : Profile) :
    oneTwo k A B C D = oneTwo k A D B C := by
  unfold oneTwo
  rw [cross_comm k D B, cross_comm k D C]
  ac_rfl

def three (k : Nat) (A B C D : Profile) : Nat :=
  orientations (lo k) (hi k) fun h g => triple h g A B C D

private theorem cross_eq (k : Nat) (A B : Profile) :
    cross k A B = orientations (lo k) (hi k) (fun p q => A p * B q) := rfl

/-- Exact decomposition of a joined profile by the number of occupied
grandchildren. The boundary between one and two is immaterial for the switch. -/
theorem decompose (k : Nat) (A B C D : Profile) :
    join (join A B) (join C D) k = oneTwo k A B C D + three k A B C D + four k A B C D := by
  by_cases hk : lo k = hi k <;>
    simp only [join, oneTwo, three, four, triple, cross_eq k, orientations, hk, if_true, if_false, if_pos, if_neg, Nat.add_mul, Nat.mul_add] <;>
    ac_rfl

/-- Four-subtree exchange for all target sizes from four onwards. The only
required comparisons run from A to C and from B to D. -/
theorem switch {k H : Nat} {A B C D : Profile}
    (hk : 4 ≤ k) (hH : hi k ≤ H)
    (hac : Compatible A C H) (hbd : Compatible B D H) :
    join (join A B) (join C D) k ≤ join (join A D) (join B C) k := by
  rw [decompose, decompose, oneTwo_switch k A B C D]
  apply Nat.add_le_add _ (four_le hk hH hac hbd)
  apply Nat.add_le_add_left
  apply orientations_mono <;> apply triple_le hac hbd <;> simp only [lo, hi] at * <;> omega

end CSW.Exchange
