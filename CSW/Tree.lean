import Init

/-!
# Finite binary-tree inducibility

Source: Czabarka, Székely and Wagner, arXiv:1601.07149v1, pp. 1–2
(rooted full binary trees and leaf-subset counts), p. 5 (even trees), and
p. 8 (Conjecture 1). Child positions distinguish occurrences in a host.
The comparison of the induced trees permits swapping children at every fork.
-/

namespace CSW

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def leaves : Tree → Nat
  | .leaf => 1
  | .fork l r => leaves l + leaves r

/-- Root-preserving isomorphism, allowing an independent swap at every fork. -/
def sameShape : Tree → Tree → Bool
  | .leaf, .leaf => true
  | .fork a b, .fork c d =>
    (sameShape a c && sameShape b d) || (sameShape a d && sameShape b c)
  | _, _ => false

/-- Suppress an empty side and its unary parent; retain a two-sided root. -/
def joinRestriction : Option Tree → Option Tree → Option Tree
  | none, r => r
  | some l, none => some l
  | some l, some r => some (.fork l r)

/-- One entry for each subset of the host's distinct leaf positions.
At a leaf the two entries are the absent and present choices. At a fork
the two independent child choices determine exactly one parent choice.
Repeated output trees record different subsets and must remain in the list. -/
def restrictions : Tree → List (Option Tree)
  | .leaf => [none, some .leaf]
  | .fork l r =>
    (restrictions l).flatMap fun a =>
      (restrictions r).map fun b => joinRestriction a b

def «matches» (pattern : Tree) : Option Tree → Bool
  | none => false
  | some result => sameShape pattern result

/-- Number of subsets inducing the pattern. A successful comparison forces
the selected subset to have exactly as many leaves as the pattern. -/
def copies (pattern host : Tree) : Nat :=
  (restrictions host).countP (CSW.matches pattern)

/-- The positive-size even tree. The two child sizes are floor(n/2)
and ceil(n/2). Both are positive and strictly smaller when n exceeds one. -/
def evenTree (n : Nat) (hn : 0 < n) : Tree :=
  if h : n = 1 then .leaf
  else .fork (evenTree (n / 2) (by omega))
             (evenTree (n - n / 2) (by omega))
termination_by n
decreasing_by all_goals omega

/-- CSW Conjecture 1. The even host attains a maximum at each fixed size. -/
def CSWConjecture1 : Prop :=
  ∀ (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) (T : Tree),
    leaves T = n →
      copies (evenTree k hk) T ≤
        copies (evenTree k hk) (evenTree n (Nat.lt_of_lt_of_le hk hkn))

section Checks

private def cherry : Tree := .fork .leaf .leaf
private def three : Tree := .fork .leaf cherry
private def balancedFour : Tree := .fork cherry cherry

-- The asymmetric two branches may be exchanged.
example : sameShape three (.fork cherry .leaf) = true := by decide
-- The two cherry branches are distinct positions. Six pairs survive.
example : copies cherry balancedFour = 6 := by decide
-- A singleton's restriction discards its entire ancestral path.
example : copies .leaf three = 3 := by decide
-- A successful full selection with repeated branch shapes counts once.
example : copies balancedFour balancedFour = 1 := by decide
-- Equal leaf counts alone cannot establish a match.
example : copies balancedFour (.fork three .leaf) = 0 := by decide

#guard sameShape (evenTree 5 (by decide)) (.fork cherry three)
#guard copies (evenTree 3 (by decide)) (evenTree 5 (by decide)) == 10

end Checks

theorem sameShape_fork_iff {a b c d : Tree} :
    sameShape (.fork a b) (.fork c d) = true ↔
      (sameShape a c = true ∧ sameShape b d = true) ∨
      (sameShape a d = true ∧ sameShape b c = true) := by
  simp [sameShape]

theorem sameShape_refl (a : Tree) : sameShape a a = true := by
  induction a with
  | leaf => rfl
  | fork l r hl hr => exact sameShape_fork_iff.mpr (.inl ⟨hl, hr⟩)

theorem sameShape_symm (a b : Tree) : sameShape a b = sameShape b a := by
  induction a generalizing b with
  | leaf => cases b <;> rfl
  | fork l r hl hr =>
    cases b with
    | leaf => rfl
    | fork c d =>
      simp only [sameShape, hl c, hl d, hr c, hr d]
      rw [Bool.and_comm (sameShape d l) (sameShape c r)]

theorem sameShape_trans {a b c : Tree}
    (ab : sameShape a b = true) (bc : sameShape b c = true) :
    sameShape a c = true := by
  induction a generalizing b c with
  | leaf => cases b <;> cases c <;> simp_all [sameShape]
  | fork l r hl hr =>
    cases b with
    | leaf => simp [sameShape] at ab
    | fork b₁ b₂ =>
      cases c with
      | leaf => simp [sameShape] at bc
      | fork c₁ c₂ =>
        rw [sameShape_fork_iff] at ab bc ⊢
        rcases ab with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases bc with ⟨v, w⟩ | ⟨v, w⟩
        · exact .inl ⟨hl x v, hr y w⟩
        · exact .inr ⟨hl x v, hr y w⟩
        · exact .inr ⟨hl x w, hr y v⟩
        · exact .inl ⟨hl x w, hr y v⟩

theorem sameShape_fork_swap (l r : Tree) :
    sameShape (.fork l r) (.fork r l) = true :=
  sameShape_fork_iff.mpr (.inr ⟨sameShape_refl l, sameShape_refl r⟩)

theorem leaves_eq_of_sameShape {a b : Tree} (h : sameShape a b = true) :
    leaves a = leaves b := by
  induction a generalizing b with
  | leaf => cases b <;> simp_all [sameShape, leaves]
  | fork l r hl hr =>
    cases b with
    | leaf => simp [sameShape] at h
    | fork c d =>
      rcases sameShape_fork_iff.mp h with ⟨x, y⟩ | ⟨x, y⟩
      · change leaves l + leaves r = leaves c + leaves d
        rw [hl x, hr y]
      · change leaves l + leaves r = leaves c + leaves d
        rw [hl x, hr y, Nat.add_comm]

theorem leaves_evenTree (n : Nat) (hn : 0 < n) : leaves (evenTree n hn) = n := by
  rw [evenTree]
  split
  · rename_i h
    simp [leaves, h]
  · simp only [leaves]
    rw [leaves_evenTree (n / 2) (by omega), leaves_evenTree (n - n / 2) (by omega)]
    omega
termination_by n
decreasing_by all_goals omega

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [leaves]; omega

/-- The source's local balance condition is imposed at every internal vertex. -/
def IsEven : Tree → Prop
  | .leaf => True
  | .fork l r => IsEven l ∧ IsEven r ∧ leaves l ≤ leaves r + 1 ∧ leaves r ≤ leaves l + 1

theorem isEven_evenTree (n : Nat) (hn : 0 < n) : IsEven (evenTree n hn) := by
  rw [evenTree]
  split
  · trivial
  · exact ⟨isEven_evenTree (n / 2) (by omega),
           isEven_evenTree (n - n / 2) (by omega),
           by simp only [leaves_evenTree]; omega,
           by simp only [leaves_evenTree]; omega⟩
termination_by n
decreasing_by all_goals omega

/-- Every recursively even tree represents the canonical shape of its size. -/
theorem sameShape_evenTree_of_isEven (t : Tree) (h : IsEven t) :
    sameShape t (evenTree (leaves t) (leaves_pos t)) = true := by
  induction t with
  | leaf => rw [evenTree]; rfl
  | fork l r hl hr =>
    rcases h with ⟨el, er, lr, rl⟩
    have pl := leaves_pos l
    have pr := leaves_pos r
    simp only [leaves]
    rw [evenTree]
    split
    · omega
    · apply sameShape_fork_iff.mpr
      by_cases ord : leaves l ≤ leaves r
      · have a : (leaves l + leaves r) / 2 = leaves l := by omega
        have b : leaves l + leaves r - (leaves l + leaves r) / 2 = leaves r := by omega
        exact .inl ⟨by simpa only [a] using hl el, by simpa only [b] using hr er⟩
      · have a : (leaves l + leaves r) / 2 = leaves r := by omega
        have b : leaves l + leaves r - (leaves l + leaves r) / 2 = leaves l := by omega
        exact .inr ⟨by simpa only [b] using hl el, by simpa only [a] using hr er⟩

end CSW
