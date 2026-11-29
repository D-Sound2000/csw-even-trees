import CSW.Counting

namespace CSW.Clone

/-- One indexed term for every possible host leaf at which one cherry is grafted.
Different positions remain different terms even if two resulting hosts are isomorphic. -/
def total : Tree → (Tree → Nat) → Nat
  | .leaf, g => g (.fork .leaf .leaf)
  | .fork l r, g =>
    total l (fun a => g (.fork a r)) + total r (fun b => g (.fork l b))

theorem total_const (t : Tree) (c : Nat) :
    total t (fun _ => c) = leaves t * c := by
  induction t with
  | leaf => simp [total, leaves]
  | fork l r il ir => simp only [total, leaves, il, ir, Nat.add_mul]

theorem total_add (t : Tree) (f g : Tree → Nat) :
    total t (fun a => f a + g a) = total t f + total t g := by
  induction t generalizing f g with
  | leaf => rfl
  | fork l r il ir =>
    simp only [total, il, ir]
    omega

theorem total_mul_left (t : Tree) (c : Nat) (f : Tree → Nat) :
    total t (fun a => c * f a) = c * total t f := by
  induction t generalizing f with
  | leaf => rfl
  | fork l r il ir =>
    simp only [total, il, ir, Nat.mul_add]

theorem total_mul_right (t : Tree) (f : Tree → Nat) (c : Nat) :
    total t (fun a => f a * c) = total t f * c := by
  simpa only [Nat.mul_comm _ c] using total_mul_left t c f

/-- An upper bound that holds for every one-leaf-larger host also bounds the sum. -/
theorem total_upper (t : Tree) (f : Tree → Nat) (c : Nat)
    (upper : ∀ u, leaves u = leaves t + 1 → f u ≤ c) :
    total t f ≤ leaves t * c := by
  induction t generalizing c f with
  | leaf =>
    simpa only [total, leaves, Nat.one_mul] using upper (.fork .leaf .leaf) rfl
  | fork l r il ir =>
    rw [total, leaves, Nat.add_mul]
    apply Nat.add_le_add
    · apply il
      intro u hu
      exact upper (.fork u r) (by simp only [leaves] at *; omega)
    · apply ir
      intro u hu
      exact upper (.fork l u) (by simp only [leaves] at *; omega)

/-- The local growth property for an arbitrary target of degree k. -/
def grows (t : Tree) (k : Nat) (f : Tree → Nat) :=
  (leaves t+k)*f t ≤ total t f

private def joint (l r : Tree) (k : Nat) (f : Tree → Tree → Nat) :=
  (leaves l+leaves r+k)*f l r ≤
    total l (fun a => f a r) + total r (fun b => f l b)

private theorem joint_add {l r : Tree} {k : Nat} {f g : Tree → Tree → Nat}
    (hf : joint l r k f) (hg : joint l r k g) :
    joint l r k (fun a b => f a b + g a b) := by
  unfold joint at *
  simp only [Nat.mul_add, total_add]
  apply Nat.le_trans (Nat.add_le_add hf hg)
  apply Nat.le_of_eq
  ac_rfl

private theorem joint_left (l r : Tree) (k : Nat) (f : Tree → Nat)
    (hf : grows l k f) : joint l r k (fun a _ => f a) := by
  unfold grows at hf
  unfold joint
  rw [total_const]
  have h := Nat.add_le_add_right hf (leaves r * f l)
  simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem joint_right (l r : Tree) (k : Nat) (f : Tree → Nat)
    (hf : grows r k f) : joint l r k (fun _ b => f b) := by
  unfold grows at hf
  unfold joint
  rw [total_const]
  have h := Nat.add_le_add_left hf (leaves l * f r)
  simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem joint_product (l r : Tree) (ka kb : Nat) (f g : Tree → Nat)
    (hf : grows l ka f) (hg : grows r kb g) :
    joint l r (ka+kb) (fun a b => f a * g b) := by
  unfold grows at hf hg
  unfold joint
  rw [total_mul_left, total_mul_right]
  have h := Nat.add_le_add (Nat.mul_le_mul_right (g r) hf) (Nat.mul_le_mul_left (f l) hg)
  calc
    _ = ((leaves l+ka)*f l)*g r + f l*((leaves r+kb)*g r) := by
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl
    _ ≤ _ := h

/-- Duplicate one leaf and allow an old successful subset to use at most one
new twin. Summing over the choice of duplicated leaf proves this inequality. -/
theorem lower_total (t : Tree) : ∀ p, grows t (leaves p) (copies p) := by
  induction t with
  | leaf =>
    intro p
    cases p with
    | leaf => change 2 ≤ 2; decide
    | fork a b =>
      unfold grows
      simp [copies_leaf_host, sameShape, leaves]
  | fork l r il ir =>
    intro p
    cases p with
    | leaf =>
      have l' := il .leaf
      have r' := ir .leaf
      have both := joint_add (joint_left l r 1 _ l') (joint_right l r 1 _ r')
      simpa only [grows, joint, total, copies_leaf, leaves] using both
    | fork a b =>
      let p := Tree.fork a b
      have base := joint_add (joint_left l r (leaves p) _ (il p))
        (joint_right l r (leaves p) _ (ir p))
      have forward := joint_product l r (leaves a) (leaves b) _ _ (il a) (ir b)
      have main := joint_add base forward
      by_cases h : sameShape a b = true
      · simpa only [grows, joint, leaves, total, copies_fork_fork, h,
          if_true, Nat.add_zero, p] using main
      · have rev := joint_product l r (leaves b) (leaves a) _ _ (il b) (ir a)
        rw [Nat.add_comm (leaves b) (leaves a)] at rev
        have all := joint_add main rev
        simpa only [grows, joint, leaves, total, copies_fork_fork, h,
          if_false, p] using all

end Clone

/-- Complementary growth for the semantic counts from extremality of the
smaller target s at host size n+1. This argument applies at every host parity. -/
theorem clone_lower_growth (s n : Nat) (hs : 0 < s) (hn : 0 < n)
    (optimal : ∀ T : Tree, leaves T = n+1 → count s T ≤ F s (n+1)) :
    (n+s)*F s n ≤ n*F s (n+1) := by
  let host := evenTree n hn
  let pattern := evenTree s hs
  have hostSize : leaves host = n := leaves_evenTree n hn
  have patternSize : leaves pattern = s := leaves_evenTree s hs
  have lo := Clone.lower_total host pattern
  unfold Clone.grows at lo
  have hi := Clone.total_upper host (copies pattern) (F s (n+1)) (by
    intro t h
    simpa only [count_pos hs] using optimal t (by simpa only [hostSize] using h))
  have b := Nat.le_trans lo hi
  simpa only [hostSize, patternSize, balanced_count_pos hn, count_pos hs, pattern, host] using b

#print axioms clone_lower_growth

end CSW
