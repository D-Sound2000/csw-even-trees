import Dary.RootProfile
import Dary.ProfileMultiplicity
import Mathlib.Tactic.Ring.Basic

/-! A direct finite LOW certificate implies improvement for every choice of
the middle branches. The determinant coordinates are natural numbers accompanied
by additive equations, so no negative integer is silently truncated. -/

namespace Dary.Root.DirectLow
noncomputable section

structure Quad where
  c0 : Nat
  c1 : Nat
  c2 : Nat

def quadratic (x y : Nat × Nat) : Quad :=
  ⟨x.1*y.1, x.1*y.2+x.2*y.1, x.2*y.2⟩

/-- Convolution with the three determinant coordinates. Out-of-range lower
indices never contribute. -/
def gain (c : Quad) (weights : Nat → Nat) : Nat → Nat
  | 0 => c.c0 * weights 0
  | 1 => c.c0 * weights 1 + c.c1 * weights 0
  | b+2 => c.c0 * weights (b+2) + c.c1 * weights (b+1) + c.c2 * weights b

def minimumGain (c : Quad) (m : Nat) (base : Nat × Nat) (r : Nat) : Nat :=
  gain c (fun i => m.choose i * base.1^(m-i) * base.2^i) r

structure Adds (oldA oldB newA newB : Nat × Nat) (delta : Quad) : Prop where
  add0 : (quadratic newA newB).c0 = (quadratic oldA oldB).c0 + delta.c0
  add1 : (quadratic newA newB).c1 = (quadratic oldA oldB).c1 + delta.c1
  add2 : (quadratic newA newB).c2 = (quadratic oldA oldB).c2 + delta.c2

/-- Natural subtraction is safe here only with the three order certificates. -/
def naturalDelta (o₁ o₂ n₁ n₂ : Nat × Nat) : Quad :=
  ⟨(quadratic n₁ n₂).c0 - (quadratic o₁ o₂).c0,
   (quadratic n₁ n₂).c1 - (quadratic o₁ o₂).c1,
   (quadratic n₁ n₂).c2 - (quadratic o₁ o₂).c2⟩

theorem adds_of_nonnegative (o₁ o₂ n₁ n₂ : Nat × Nat)
    (h0 : (quadratic o₁ o₂).c0 ≤ (quadratic n₁ n₂).c0)
    (h1 : (quadratic o₁ o₂).c1 ≤ (quadratic n₁ n₂).c1)
    (h2 : (quadratic o₁ o₂).c2 ≤ (quadratic n₁ n₂).c2) :
    Adds o₁ o₂ n₁ n₂ (naturalDelta o₁ o₂ n₁ n₂) := by
  constructor <;> simp only [naturalDelta] <;> omega

theorem signed_eq_iff_add (a b gap : Nat) :
    (a : Int) - (b : Int) = (gap : Int) ↔ a = b + gap := by omega

/-- The three nonnegative signed differences used by the checker are exactly
the three additive identities used by the source-level argument. -/
theorem adds_iff_signed (o₁ o₂ n₁ n₂ : Nat × Nat) (D : Quad) :
    Adds o₁ o₂ n₁ n₂ D ↔
      (((quadratic n₁ n₂).c0 : Int) - ((quadratic o₁ o₂).c0 : Int) = (D.c0 : Int)) ∧
      (((quadratic n₁ n₂).c1 : Int) - ((quadratic o₁ o₂).c1 : Int) = (D.c1 : Int)) ∧
      (((quadratic n₁ n₂).c2 : Int) - ((quadratic o₁ o₂).c2 : Int) = (D.c2 : Int)) := by
  simp only [signed_eq_iff_add]
  exact ⟨fun h => ⟨h.add0,h.add1,h.add2⟩, fun ⟨h0,h1,h2⟩ => ⟨h0,h1,h2⟩⟩

/-- The loss of contained subsets may be signed. Paying it is an inequality between sums. -/
theorem signed_within_iff (oldS oldX newS newX allowance : Nat) :
    ((oldX : Int) - (newX : Int)) - ((newS : Int) - (oldS : Int)) ≤ (allowance : Int) ↔
      oldS + oldX ≤ newS + newX + allowance := by omega

theorem two_factor_expansion (x y : Nat × Nat) (middle : List (Nat × Nat)) (b : Nat) :
    Profile.marks (x :: y :: middle) b =
      gain (quadratic x y) (Profile.marks middle) b := by
  cases b with
  | zero => simp [gain, quadratic] <;> ring1
  | succ b =>
    cases b with
    | zero => simp [gain, quadratic] <;> ring1
    | succ b => simp [gain, quadratic] <;> ring1

theorem two_factor_gain {o₁ o₂ n₁ n₂ : Nat × Nat} {D : Quad}
    (h : Adds o₁ o₂ n₁ n₂ D) (middle : List (Nat × Nat)) (b : Nat) :
    Profile.marks (n₁ :: n₂ :: middle) b =
      Profile.marks (o₁ :: o₂ :: middle) b + gain D (Profile.marks middle) b := by
  rw [two_factor_expansion n₁ n₂, two_factor_expansion o₁ o₂]
  cases b with
  | zero => simp only [gain, h.add0] <;> ring1
  | succ b =>
    cases b with
    | zero => simp only [gain, h.add0, h.add1] <;> ring1
    | succ b => simp only [gain, h.add0, h.add1, h.add2] <;> ring1

theorem gain_mono (D : Quad) {a b : Nat → Nat} (h : ∀ i, a i ≤ b i) (r : Nat) :
    gain D a r ≤ gain D b r := by
  cases r with
  | zero => exact Nat.mul_le_mul_left _ (h 0)
  | succ r =>
    cases r with
    | zero => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h 1)) (Nat.mul_le_mul_left _ (h 0))
    | succ r =>
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (h (r+2))) (Nat.mul_le_mul_left _ (h (r+1))))
        (Nat.mul_le_mul_left _ (h r))

theorem minimum_le_gain (D : Quad) (base : Nat × Nat) (middle : List (Nat × Nat))
    (hb : ∀ x ∈ middle, base.1 ≤ x.1 ∧ base.2 ≤ x.2) (r : Nat) :
    minimumGain D middle.length base r ≤ gain D (Profile.marks middle) r := by
  have hrows : (List.replicate middle.length base).Forall₂
      (fun x y : Nat × Nat => x.1 ≤ y.1 ∧ x.2 ≤ y.2) middle := by
    induction middle with
    | nil => exact .nil
    | cons a l ih =>
      rw [List.length_cons, List.replicate_succ]
      exact .cons (hb a (by simp)) (ih (fun x hx => hb x (by simp [hx])))
  apply gain_mono
  intro i
  have hm := Profile.marks_monotone hrows i
  rcases base with ⟨f,g⟩
  simpa only [Profile.marks_replicate] using hm

/-- Include both changed slots explicitly while retaining every distinguished
position of every other child. -/
def twoChildren {m : Nat} (a b : Tree) (mid : Fin m → Tree) : Fin (m+2) → Tree :=
  Fin.cases a (Fin.cases b mid)

theorem ofFn_twoChildren {α : Type} {m : Nat} (f : Tree → α) (a b : Tree) (mid : Fin m → Tree) :
    List.ofFn (fun i => f (twoChildren a b mid i)) =
      f a :: f b :: (List.ofFn (fun i => f (mid i))) := by
  simp only [twoChildren, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]

def sourceRow (d : Nat) (hd : 2 ≤ d) (k : Nat) (t : Tree) : Nat × Nat :=
  (slotCount (evenSlot d hd (k/d)) t, slotCount (evenSlot d hd (k/d+1)) t)

theorem copies_twoChildren {m k : Nat} (hd : 2 ≤ m+2) (hk : 2 ≤ k)
    (a b : Tree) (mid : Fin m → Tree) :
    copies (evenTree (m+2) k hd (by omega)) (.node (m+2) (twoChildren a b mid)) =
      (copies (evenTree (m+2) k hd (by omega)) a +
        (copies (evenTree (m+2) k hd (by omega)) b +
          (List.ofFn (fun i => copies (evenTree (m+2) k hd (by omega)) (mid i))).sum)) +
      Profile.marks (sourceRow (m+2) hd k a :: sourceRow (m+2) hd k b ::
        (List.ofFn fun i => sourceRow (m+2) hd k (mid i))) (k%(m+2)) := by
  rw [copies_even_full_root hd hk]
  change (List.ofFn (fun i => copies (evenTree (m+2) k hd _) (twoChildren a b mid i))).sum +
    Profile.marks (List.ofFn (fun i => sourceRow (m+2) hd k (twoChildren a b mid i))) _ = _
  rw [ofFn_twoChildren (copies (evenTree (m+2) k hd _)), ofFn_twoChildren (sourceRow (m+2) hd k)]
  simp only [List.sum_cons]

/-- Counts of actual leaf subsets improve at any collection of static children
whose two counts dominate those at the certified minimum. -/
theorem source_transfer {m k : Nat} (hd : 2 ≤ m+2) (hk : 2 ≤ k)
    (o₁ o₂ n₁ n₂ : Tree) (mid : Fin m → Tree) (base : Nat × Nat) (D : Quad)
    (hD : Adds (sourceRow (m+2) hd k o₁) (sourceRow (m+2) hd k o₂)
      (sourceRow (m+2) hd k n₁) (sourceRow (m+2) hd k n₂) D)
    (hmid : ∀ i, base.1 ≤ (sourceRow (m+2) hd k (mid i)).1 ∧
      base.2 ≤ (sourceRow (m+2) hd k (mid i)).2)
    (hp : copies (evenTree (m+2) k hd (by omega)) o₁ +
        copies (evenTree (m+2) k hd (by omega)) o₂ ≤
      copies (evenTree (m+2) k hd (by omega)) n₁ +
        copies (evenTree (m+2) k hd (by omega)) n₂ + minimumGain D m base (k%(m+2))) :
    copies (evenTree (m+2) k hd (by omega)) (.node (m+2) (twoChildren o₁ o₂ mid)) ≤
      copies (evenTree (m+2) k hd (by omega)) (.node (m+2) (twoChildren n₁ n₂ mid)) := by
  let rows := List.ofFn fun i => sourceRow (m+2) hd k (mid i)
  have hmin := minimum_le_gain D base rows (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hmid i) (k%(m+2))
  have hlen : rows.length = m := List.length_ofFn
  rw [hlen] at hmin
  have hc := two_factor_gain hD rows (k%(m+2))
  dsimp only [rows] at hc hmin
  rw [copies_twoChildren hd hk, copies_twoChildren hd hk, hc]
  omega

def numericRow (d : Nat) (hd : 2 ≤ d) (k n : Nat) : Nat × Nat :=
  (Profile.evenCount d hd (k/d) n, Profile.evenCount d hd (k/d+1) n)

@[simp] theorem sourceRow_even {d n : Nat} (hd : 2 ≤ d) (k : Nat) (hn : 0 < n) :
    sourceRow d hd k (evenTree d n hd hn) = numericRow d hd k n := by
  have he : ∀ j, slotCount (evenSlot d hd j) (evenTree d n hd hn) = Profile.evenCount d hd j n :=
    fun j => (sourceProfile_host hd j hn).symm.trans (sourceProfile_eq_evenCount d hd j n)
  simp only [sourceRow, numericRow, he]

/-- The two numerical checks of the LOW sweep, with the inherited lower-column
monotonicity on static capacities, give the original even-child root transfer.
This lemma handles every actual middle capacity vector, with source tree children. -/
theorem certified_even_transfer {m k s x : Nat} (hd : 2 ≤ m+2) (hk : 2 ≤ k)
    (hs : 0 < s) (hx : 1 < x) (y : Fin m → Nat) (hy : ∀ i, 0 < y i) (D : Quad)
    (hD : Adds (numericRow (m+2) hd k s) (numericRow (m+2) hd k x)
      (numericRow (m+2) hd k (s+1)) (numericRow (m+2) hd k (x-1)) D)
    (hmid : ∀ i, (numericRow (m+2) hd k s).1 ≤ (numericRow (m+2) hd k (y i)).1 ∧
      (numericRow (m+2) hd k s).2 ≤ (numericRow (m+2) hd k (y i)).2)
    (hp : Profile.evenCount (m+2) hd k s + Profile.evenCount (m+2) hd k x ≤
      Profile.evenCount (m+2) hd k (s+1) + Profile.evenCount (m+2) hd k (x-1) +
      minimumGain D m (numericRow (m+2) hd k s) (k%(m+2))) :
    copies (evenTree (m+2) k hd (by omega))
      (.node (m+2) (twoChildren (evenTree (m+2) s hd hs) (evenTree (m+2) x hd (by omega))
        (fun i => evenTree (m+2) (y i) hd (hy i)))) ≤
    copies (evenTree (m+2) k hd (by omega))
      (.node (m+2) (twoChildren (evenTree (m+2) (s+1) hd (by omega))
        (evenTree (m+2) (x-1) hd (by omega)) (fun i => evenTree (m+2) (y i) hd (hy i)))) := by
  apply source_transfer hd hk _ _ _ _ _ (numericRow (m+2) hd k s) D
  · simpa only [sourceRow_even] using hD
  · simpa only [sourceRow_even] using hmid
  · simpa only [copies_even_eq_evenCount] using hp

end
end Dary.Root.DirectLow
