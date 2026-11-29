import CSW.Counting
import CSW.Exchange

/-!
Host induction for the four-subtree switch. All tree counts in this file are
the leaf-subset counts from the source statement. The remaining inputs to
the fixed-target theorem are counts at its two smaller widths and inequalities
among the balanced-host entries at smaller widths.
-/

namespace CSW.Exchange
open CSW

def profile (T : Tree) : Profile := fun s => count s T
def table (n : Nat) : Profile := fun s => F s n

theorem profile_even (n : Nat) (hn : 0 < n) : profile (evenTree n hn) = table n := by
  funext s
  exact (balanced_count_pos hn s).symm

/-- At zero all entries vanish, and at one the root-crossing term vanishes. -/
theorem profile_fork (L R : Tree) :
    profile (.fork L R) = join (profile L) (profile R) := by
  funext k
  by_cases hk : k < 2
  · have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · simp [profile, join, cross, orientations, lo, hi, count_zero]
    · simp [profile, join, cross, orientations, lo, hi, count_zero, count_one, leaves]
  · obtain ⟨d, hd | hd⟩ : ∃ d, k = 2*d ∨ k = 2*d+1 := ⟨k/2, by omega⟩
    · have p : lo (2*d) = d := by unfold lo; omega
      have q : hi (2*d) = d := by unfold hi; omega
      rw [hd]
      simpa [profile, join, cross, orientations, p, q] using
        count_fork_even d (by omega) L R
    · have p : lo (2*d+1) = d := by unfold lo; omega
      have q : hi (2*d+1) = d+1 := by unfold hi; omega
      have neq : d ≠ d+1 := by omega
      rw [hd]
      simpa [profile, join, cross, orientations, p, q, neq, Nat.add_assoc] using
        count_fork_odd d (by omega) L R

theorem profile_leaf_large {k : Nat} (hk : 2 ≤ k) : profile .leaf k = 0 := by
  have hne : k ≠ 1 := by omega
  simp [profile, count_leaf_host, hne]

private theorem even_one : evenTree 1 (by decide) = .leaf := by rw [evenTree]; simp

private theorem table_one_large {k : Nat} (hk : 2 ≤ k) : table 1 k = 0 := by
  rw [← profile_even 1 (by decide), even_one, profile_leaf_large hk]

theorem table_split {n : Nat} (hn : 2 ≤ n) :
    table n = join (table (lo n)) (table (hi n)) := by
  have hp : 0 < n := by omega
  have neq : n ≠ 1 := by omega
  rw [← profile_even n hp, evenTree]
  simp only [dif_neg neq, profile_fork, profile_even, lo, hi]

/-- A center may have the larger child on either side. -/
theorem center (k a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≤ b+1) (hba : b ≤ a+1) :
    join (table a) (table b) k = table (a+b) k := by
  rw [table_split (n := a+b) (by omega)]
  by_cases ord : a ≤ b
  · have hl : lo (a+b) = a := by unfold lo; omega
    have hh : hi (a+b) = b := by unfold hi; omega
    rw [hl, hh]
  · have hl : lo (a+b) = b := by unfold lo; omega
    have hh : hi (a+b) = a := by unfold hi; omega
    rw [hl, hh, join_comm k (table a) (table b)]

/-- A singleton can be rotated into the smaller part of a fork when both
root parts demanded by the target have at least two leaves. -/
theorem singleton_rotation {k : Nat} (hk : 4 ≤ k) (C D : Profile) :
    join (table 1) (join C D) k ≤ join (join (table 1) C) D k := by
  have hl : 2 ≤ lo k := by unfold lo; omega
  have hh : 2 ≤ hi k := by unfold hi; omega
  have dead (V : Profile) : join (table 1) V k = V k := by
    by_cases same : lo k = hi k <;>
      simp [join, cross, orientations, same, table_one_large (k := k) (by omega),
        table_one_large hl, table_one_large hh]
  have inc (s : Nat) : C s ≤ join (table 1) C s := by unfold join; omega
  rw [dead]
  exact join_mono (inc _) (Nat.le_refl _) (inc _) (inc _) (Nat.le_refl _) (Nat.le_refl _)

/-- Fixed-target extremality, extended to hosts smaller than the target. -/
def Optimal (s : Nat) : Prop := ∀ T : Tree, profile T s ≤ table (leaves T) s

theorem balanced_children {s a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ∀ T : Tree, leaves T = a+b → profile T s ≤ table (a+b) s) :
    join (table a) (table b) s ≤ table (a+b) s := by
  let T := Tree.fork (evenTree a ha) (evenTree b hb)
  have sz : leaves T = a+b := by simp [T, leaves, leaves_evenTree]
  simpa only [T, profile_fork, profile_even] using h T sz

private theorem children_bound {k n a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsmall : a+b < n)
    (ind : ∀ T : Tree, leaves T < n → profile T k ≤ table (leaves T) k)
    (lp : Optimal (lo k)) (hp : Optimal (hi k)) :
    ∀ s, s = k ∨ s = lo k ∨ s = hi k → join (table a) (table b) s ≤ table (a+b) s := by
  intro s hs
  apply balanced_children ha hb
  intro T hT
  rw [← hT]
  rcases hs with rfl | rfl | rfl
  · exact ind T (by omega)
  · exact lp T
  · exact hp T

private theorem ordered_bound {k a b : Nat}
    (hk : 4 ≤ k) (ha : 1 ≤ a) (hab : a ≤ b)
    (ind : ∀ T : Tree, leaves T < a+b → profile T k ≤ table (leaves T) k)
    (lp : Optimal (lo k)) (hp : Optimal (hi k))
    (comp : ∀ u v, 1 ≤ u → u ≤ v → Compatible (table u) (table v) (hi k)) :
    join (table a) (table b) k ≤ table (a+b) k := by
  by_cases centered : b ≤ a+1
  · exact Nat.le_of_eq (center k a b ha (by omega) (by omega) centered)
  have b₂ : 2 ≤ b := by omega
  let C := lo b
  let D := hi b
  have cpos : 1 ≤ C := by dsimp [C, lo]; omega
  have dpos : 1 ≤ D := by dsimp [D, hi]; omega
  have hCD : C+D = b := by dsimp [C, D, lo, hi]; omega
  have cd : C ≤ D := by dsimp [C, D, lo, hi]; omega
  have dc : D ≤ C+1 := by dsimp [C, D, lo, hi]; omega
  have bsplit : table b = join (table C) (table D) := table_split b₂
  by_cases sing : a = 1
  · subst a
    have left := children_bound (k := k) (n := 1+b) (a := 1) (b := C)
      (by decide) cpos (by omega) ind lp hp
    calc
      join (table 1) (table b) k = join (table 1) (join (table C) (table D)) k := by rw [bsplit]
      _ ≤ join (join (table 1) (table C)) (table D) k := singleton_rotation hk _ _
      _ ≤ join (table (1+C)) (table D) k :=
        join_mono (left _ (Or.inl rfl)) (Nat.le_refl _)
          (left _ (Or.inr (Or.inl rfl))) (left _ (Or.inr (Or.inr rfl)))
          (Nat.le_refl _) (Nat.le_refl _)
      _ = table ((1+C)+D) k := center k _ _ (by omega) dpos (by omega) (by omega)
      _ = table (1+b) k := by rw [Nat.add_assoc, hCD]
  · let A := lo a
    let B := hi a
    have apos : 1 ≤ A := by dsimp [A, lo]; omega
    have bpos : 1 ≤ B := by dsimp [B, hi]; omega
    have hAB : A+B = a := by dsimp [A, B, lo, hi]; omega
    have ab : A ≤ B := by dsimp [A, B, lo, hi]; omega
    have ba : B ≤ A+1 := by dsimp [A, B, lo, hi]; omega
    have ac : A ≤ C := by dsimp [A, C, lo]; omega
    have bd : B ≤ D := by dsimp [B, D, hi]; omega
    have asplit : table a = join (table A) (table B) := table_split (by omega)
    have ad := children_bound (k := k) apos dpos (by omega : A+D < a+b) ind lp hp
    have bc := children_bound (k := k) bpos cpos (by omega : B+C < a+b) ind lp hp
    calc
      join (table a) (table b) k =
          join (join (table A) (table B)) (join (table C) (table D)) k := by rw [asplit, bsplit]
      _ ≤ join (join (table A) (table D)) (join (table B) (table C)) k :=
        switch hk (Nat.le_refl _) (comp A C apos ac) (comp B D bpos bd)
      _ ≤ join (table (A+D)) (table (B+C)) k :=
        join_mono (ad _ (Or.inl rfl)) (bc _ (Or.inl rfl))
          (ad _ (Or.inr (Or.inl rfl))) (ad _ (Or.inr (Or.inr rfl)))
          (bc _ (Or.inr (Or.inl rfl))) (bc _ (Or.inr (Or.inr rfl)))
      _ = table ((A+D)+(B+C)) k := center k _ _ (by omega) (by omega) (by omega) (by omega)
      _ = table (a+b) k := by congr 1 <;> omega

/-- The exchange-to-extremality implication, including fixed small hosts,
singleton rotation, both possible root orders, ties, and both optimizations
of the children. -/
theorem optimal_of_compatible {k : Nat}
    (hk : 4 ≤ k) (lp : Optimal (lo k)) (hp : Optimal (hi k))
    (comp : ∀ u v, 1 ≤ u → u ≤ v → Compatible (table u) (table v) (hi k)) :
    Optimal k := by
  have bound : ∀ n T, leaves T = n → profile T k ≤ table n k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T hT
      cases T with
      | leaf =>
        have hn : n = 1 := hT.symm
        rw [hn, ← profile_even 1 (by decide), even_one]
        exact Nat.le_refl _
      | fork L R =>
        have hn : leaves L + leaves R = n := hT
        have hL := leaves_pos L
        have hR := leaves_pos R
        have ind : ∀ t : Tree, leaves t < n → profile t k ≤ table (leaves t) k :=
          fun t h => ih (leaves t) h t rfl
        have step : profile (.fork L R) k ≤ join (table (leaves L)) (table (leaves R)) k := by
          rw [profile_fork]
          exact join_mono (ind L (by omega)) (ind R (by omega)) (lp L) (hp L) (lp R) (hp R)
        apply Nat.le_trans step
        by_cases lr : leaves L ≤ leaves R
        · subst n
          exact ordered_bound hk hL lr ind lp hp comp
        · have rev : leaves R + leaves L = n := by omega
          rw [join_comm, ← rev]
          apply ordered_bound hk hR (by omega) _ lp hp comp
          intro t ht
          exact ind t (by omega)
  exact fun T => bound (leaves T) T rfl

#print axioms switch
#print axioms optimal_of_compatible

end CSW.Exchange
