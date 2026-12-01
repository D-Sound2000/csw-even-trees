import Dary.RootSource
import Dary.TreeEven
import Dary.LeafSize

/-! Reducing the original host problem to its finite root partition scores. -/
namespace Dary.Root
noncomputable section
open Classical

theorem ofFn_sum_pos {m : Nat} (hm : 0 < m) {f : Fin m → Nat} (hf : ∀ i, 0 < f i) :
    0 < (List.ofFn f).sum := by
  cases m with
  | zero => omega
  | succ m =>
    rw [List.ofFn_succ, List.sum_cons]
    exact Nat.lt_of_lt_of_le (hf 0) (Nat.le_add_right _ _)

theorem positive_leaves {d : Nat} {T : Tree} (ht : Arity d T) : 0 < leaves T := by
  induction T with
  | leaf => decide
  | node m ch ih => exact ofFn_sum_pos (by have := ht.1; omega) (fun i => ih i (ht.2.2 i))

theorem even_branches_closed {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k) {q : Shape}
    (hq : some q ∈ ingredients (evenTree d k hd hk)) :
    ∃ j, ∃ hj : 0 < j, q = shape (evenTree d j hd hj) := by
  classical
  by_cases h1 : k = 1
  · subst k
    rw [evenTree_one] at hq
    have : q = shape .leaf := by simpa [ingredients] using hq
    exact ⟨1, by decide, by simpa using this⟩
  by_cases hkd : k ≤ d
  · rw [evenTree_star hd (by omega) hkd] at hq
    simp only [star, ingredients, Finset.mem_insert, List.mem_toFinset, List.mem_ofFn,
      Option.some.injEq, reduceCtorEq, false_or] at hq
    rcases hq with hs | ⟨i, h⟩
    · exact ⟨k, hk, by rw [evenTree_star hd (by omega) hkd]; exact hs⟩
    · exact ⟨1, by decide, by simpa using h.symm⟩
  have hdk : d < k := by omega
  rw [evenTree_node hd hdk] at hq
  simp only [ingredients, Finset.mem_insert, List.mem_toFinset, List.mem_ofFn,
    Option.some.injEq, reduceCtorEq, false_or] at hq
  rcases hq with hs | ⟨i, h⟩
  · exact ⟨k, hk, by rw [evenTree_node hd hdk]; exact hs⟩
  · exact ⟨branchSize d k i, branchSize_pos (by omega) (by omega) _, h.symm⟩

/-- Upper bound on a root after replacing each child by its even tree.
The only hypotheses compare genuine leaf-subset counts on its children. -/
theorem replace_children {d k m : Nat} (hd : 2 ≤ d) (hk : 0 < k)
    (ch : Fin m → Tree) (hch : ∀ i, Arity d (ch i))
    (ih : ∀ i j (hj : 0 < j), copies (evenTree d j hd hj) (ch i) ≤
      copies (evenTree d j hd hj) (evenTree d (leaves (ch i)) hd (positive_leaves (hch i)))) :
    copies (evenTree d k hd hk) (.node m ch) ≤
      score (rootKeys (evenTree d k hd hk) m)
        (fun a i => slotCount (a i) (evenTree d (leaves (ch i)) hd (positive_leaves (hch i)))) := by
  rw [copies_node]
  apply score_mono
  intro a ha i
  cases h : a i with
  | none => simp
  | some q =>
    have hq := (mem_rootKeys.mp ha).1 i
    rw [h] at hq
    obtain ⟨j, hj, rfl⟩ := even_branches_closed hd hk hq
    simp only [slotCount_some]
    exact ih i j hj

/-- An admissible integer partition is the vector of positive actual child
sizes. Omitted slots create no choices. The number of actual slots may be
anywhere between two and the arity bound. -/
def PartitionCriterion (d : Nat) (hd : 2 ≤ d) : Prop :=
  ∀ (m : Nat) (hm : 2 ≤ m), m ≤ d → ∀ (x : Fin m → Nat) (hx : ∀ i, 0 < x i)
    (k : Nat) (hk : 0 < k),
    score (rootKeys (evenTree d k hd hk) m)
      (fun a i => slotCount (a i) (evenTree d (x i) hd (hx i))) ≤
      copies (evenTree d k hd hk) (evenTree d (List.ofFn x).sum hd
        (ofFn_sum_pos (by omega) hx))

/-- All positive widths, including zero-count widths above the host. -/
def HostExtremality (d : Nat) (hd : 2 ≤ d) : Prop :=
  ∀ (T : Tree) (ht : Arity d T) (k : Nat) (hk : 0 < k),
    copies (evenTree d k hd hk) T ≤
    copies (evenTree d k hd hk) (evenTree d (leaves T) hd (positive_leaves ht))

/-- Induction on host structure proves all target widths simultaneously. -/
theorem host_of_partition {d : Nat} {hd : 2 ≤ d} (h : PartitionCriterion d hd) :
    HostExtremality d hd := by
  intro t
  induction t with
  | leaf =>
    intro ht k hk
    simp [leaves]
  | node m ch ih =>
    intro ht k hk
    exact (replace_children hd hk ch ht.2.2 (fun i => ih i (ht.2.2 i))).trans
      (h m ht.1 ht.2.1 (fun i => leaves (ch i)) (fun i => positive_leaves (ht.2.2 i)) k hk)

/-- Conversely the join of even children realizes every proposed score. -/
theorem partition_of_host {d : Nat} {hd : 2 ≤ d} (h : HostExtremality d hd) :
    PartitionCriterion d hd := by
  intro m hm hmd x hx k hk
  let ch := fun i => evenTree d (x i) hd (hx i)
  have ht : Arity d (.node m ch) := ⟨hm, hmd, fun i => arity_evenTree _ _ _ _⟩
  have he : leaves (.node m ch) = (List.ofFn x).sum := by
    change (List.ofFn fun i => leaves (evenTree d (x i) hd (hx i))).sum = _
    simp only [leaves_evenTree]
  have hh := h (.node m ch) ht k hk
  rw [copies_node] at hh
  simpa only [he] using hh

theorem partition_iff_host (d : Nat) (hd : 2 ≤ d) :
    PartitionCriterion d hd ↔ HostExtremality d hd :=
  ⟨host_of_partition, partition_of_host⟩

theorem finiteExtremality_of_partitions (h : ∀ d (hd : 2 ≤ d), PartitionCriterion d hd) :
    FiniteExtremality := by
  intro d n k hd hk _ T ht he
  subst n
  exact host_of_partition (h d hd) T ht k hk

/-- The conventional range k ≤ n is equivalent since all larger targets have zero copies. -/
theorem finiteExtremality_iff_partitions :
    FiniteExtremality ↔ ∀ d (hd : 2 ≤ d), PartitionCriterion d hd := by
  refine ⟨?_, finiteExtremality_of_partitions⟩
  intro h d hd
  apply partition_of_host
  intro T ht k hk
  by_cases hkn : k ≤ leaves T
  · exact h d _ k hd hk hkn T ht rfl
  · rw [copies_eq_zero_of_lt (by simpa only [leaves_evenTree] using Nat.lt_of_not_ge hkn :
        leaves T < leaves (evenTree d k hd hk))]
    exact Nat.zero_le _

end
end Dary.Root
