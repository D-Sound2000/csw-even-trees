import Dary.TreeCore
import Dary.Profile

namespace Dary

/-- Every nonempty subset of the arms of a star restricts on these positions. -/
def star (n : Nat) : Tree := .node n (fun _ => .leaf)

theorem ofFn_const {α} (n : Nat) (x : α) :
    (List.ofFn fun _ : Fin n => x) = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, ih, List.replicate_succ]

@[simp] theorem leaves_star (n : Nat) : leaves (star n) = n := by
  simp [star, leaves, ofFn_const]

/-- For a full d-child split the low widths precede the high widths. -/
def branchSize (d n : Nat) (i : Fin d) : Nat :=
  (Profile.capacities d n).get ⟨i.val, by
    rw [Profile.capacities_length _ _ (Nat.zero_lt_of_lt i.isLt)]
    exact i.isLt⟩

theorem branchSize_mem (d n : Nat) (i : Fin d) :
    branchSize d n i ∈ Profile.capacities d n := List.get_mem _ _

theorem ofFn_branchSize (d n : Nat) (hd : 0 < d) :
    List.ofFn (branchSize d n) = Profile.capacities d n := by
  apply List.ext_getElem
  · simp [Profile.capacities_length _ _ hd]
  · intros; simp [branchSize, List.get_eq_getElem]

theorem branchSize_cases (d n : Nat) (i : Fin d) :
    branchSize d n i = n/d ∨ branchSize d n i = n/d+1 := by
  have h := branchSize_mem d n i
  simp only [Profile.capacities, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem branchSize_pos {d n : Nat} (hd : 0 < d) (hn : d ≤ n) (i : Fin d) :
    0 < branchSize d n i := by
  have hp := Nat.div_pos hn hd
  rcases branchSize_cases d n i with h | h <;> omega

theorem branchSize_lt {d n : Nat} (hd : 2 ≤ d) (hn : d < n) (i : Fin d) :
    branchSize d n i < n := Profile.capacities_strict _ _ hd hn (branchSize_mem _ _ _)

theorem natSum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem sum_capacities (d n : Nat) (hd : 0 < d) : (Profile.capacities d n).sum = n := by
  have hm := Nat.mod_lt n hd
  have h : d - n % d + n % d = d := by omega
  have hs := Nat.mod_add_div n d
  simp only [Profile.capacities, natSum_append, List.sum_replicate_nat, Nat.mul_add,
    Nat.mul_one]
  rw [← Nat.add_assoc, ← Nat.add_mul, h, Nat.add_comm]
  exact hs

/-- Source recursion of Dossou-Olory and Wagner. For n>d it joins the d
balanced subtrees. For 2≤n≤d it returns the n-star. -/
def evenTree (d n : Nat) (hd : 2 ≤ d) (_hn : 0 < n) : Tree :=
  if n = 1 then .leaf
  else if hs : n ≤ d then star n
  else .node d (fun i => evenTree d (branchSize d n i) hd
    (branchSize_pos (by omega) (by omega) i))
termination_by n
decreasing_by exact branchSize_lt hd (by omega) _

@[simp] theorem evenTree_one (d : Nat) (hd : 2 ≤ d) :
    evenTree d 1 hd (by decide) = .leaf := by rw [evenTree]; simp

theorem evenTree_star {d n : Nat} (hd : 2 ≤ d) (h : 2 ≤ n) (h' : n ≤ d) :
    evenTree d n hd (by omega) = star n := by
  rw [evenTree]; simp [show n ≠ 1 by omega, h']

theorem evenTree_node {d n : Nat} (hd : 2 ≤ d) (h : d < n) :
    evenTree d n hd (by omega) = .node d (fun i => evenTree d (branchSize d n i) hd
      (branchSize_pos (by omega) (by omega) i)) := by
  rw [evenTree]; simp [show n ≠ 1 by omega, show ¬n ≤ d by omega]

@[simp] theorem leaves_evenTree (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) :
    leaves (evenTree d n hd hn) = n := by
  by_cases h1 : n = 1
  · subst n; rw [evenTree_one]; rfl
  by_cases hs : n ≤ d
  · rw [evenTree_star hd (by omega) hs, leaves_star]
  have hn' : d < n := by omega
  rw [evenTree_node hd hn']
  unfold leaves
  have hrec : (fun i => leaves (evenTree d (branchSize d n i) hd (branchSize_pos (by omega) (by omega) i))) = branchSize d n :=
    funext fun i => leaves_evenTree d (branchSize d n i) hd _
  rw [hrec, ofFn_branchSize _ _ (by omega), sum_capacities _ _ (by omega)]
termination_by n
decreasing_by exact branchSize_lt hd (by omega) _

theorem arity_evenTree (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) : Arity d (evenTree d n hd hn) := by
  by_cases h1 : n = 1
  · subst n; rw [evenTree_one]; trivial
  by_cases hs : n ≤ d
  · rw [evenTree_star hd (by omega) hs]
    exact ⟨by omega, hs, fun _ => trivial⟩
  have hn' : d < n := by omega
  rw [evenTree_node hd hn']
  exact ⟨hd, le_rfl, fun i => arity_evenTree _ _ hd _⟩
termination_by n
decreasing_by exact branchSize_lt hd (by omega) _

/-- At every internal root the arity is maximal for its leaf count and
every pair of branch sizes differs by at most one. -/
def IsEven (d : Nat) : Tree → Prop
  | .leaf => True
  | .node m ch =>
    2 ≤ m ∧ m = min d (leaves (.node m ch)) ∧
    (∀ i, IsEven d (ch i)) ∧ ∀ i j, leaves (ch i) ≤ leaves (ch j) + 1

theorem isEven_evenTree (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) :
    IsEven d (evenTree d n hd hn) := by
  have hsize := leaves_evenTree d n hd hn
  by_cases h1 : n = 1
  · subst n; rw [evenTree_one]; trivial
  by_cases hs : n ≤ d
  · rw [evenTree_star hd (by omega) hs] at hsize ⊢
    exact ⟨by omega, by change n = min d (leaves (star n)); rw [hsize, Nat.min_eq_right hs], fun _ => trivial, fun _ _ => by change 1 ≤ 2; decide⟩
  have hn' : d < n := by omega
  rw [evenTree_node hd hn'] at hsize ⊢
  refine ⟨hd, by rw [hsize, Nat.min_eq_left (by omega)], fun i => isEven_evenTree d _ hd _, ?_⟩
  intro i j
  simp only [leaves_evenTree]
  rcases branchSize_cases d n i with h | h <;> rcases branchSize_cases d n j with g | g <;> omega
termination_by n
decreasing_by exact branchSize_lt hd (by omega) _

/-- Conjecture 1.1 at finite host size, on the original unordered rooted
tree and distinguishable leaf subsets. -/
def FiniteExtremality : Prop :=
  ∀ (d n k : Nat) (hd : 2 ≤ d) (hk : 0 < k) (hkn : k ≤ n) (T : Tree),
    Arity d T → leaves T = n →
    copies (evenTree d k hd hk) T ≤ copies (evenTree d k hd hk)
      (evenTree d n hd (Nat.lt_of_lt_of_le hk hkn))

end Dary
