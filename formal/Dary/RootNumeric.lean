import Dary.RootReduction
import Dary.RootProfile

namespace Dary.Root
noncomputable section
open Classical

theorem markKeys_past {α : Type} {lo hi : α} (hne : lo ≠ hi) {m b : Nat} (h : m < b) :
    markKeys lo hi m b = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  have hh := ((mem_markKeys hne a).mp ha).2
  have he := List.count_le_length (a := hi) (l := List.ofFn a)
  simp only [List.length_ofFn] at he
  omega

theorem star_keys {k m : Nat} (hk : 2 ≤ k) :
    crossKeys (fun _ : Fin k => Tree.leaf) m = markKeys none (some (shape .leaf)) m k := by
  classical
  by_cases hm : k ≤ m
  · ext a
    rw [cross_iff_padded hk, mem_markKeys_perm (by simp) hm, ofFn_const]
  · rw [crossKeys_impossible hk (by omega), markKeys_past (by simp) (by omega)]

theorem copies_star_root {k m : Nat} (hk : 2 ≤ k) (ch : Fin m → Tree) :
    copies (star k) (.node m ch) =
      (List.ofFn (fun i => copies (star k) (ch i))).sum +
      Profile.marks (List.ofFn (fun i => (1, leaves (ch i)))) k := by
  change copies (.node k _) (.node m ch) = _
  rw [copies_node_split _ hk, star_keys hk]
  have hm := mark_score (show (none : Option Shape) ≠ some (shape .leaf) by simp) m k
    (fun i q => slotCount q (ch i))
  simpa only [slotCount_none, slotCount_some, copies_leaf, star] using
    congrArg ((List.ofFn (fun i => copies (star k) (ch i))).sum + ·) hm

theorem copies_even_underfull {d k m : Nat} (hd : 2 ≤ d) (hk : d ≤ k) (hm : m < d)
    (ch : Fin m → Tree) :
    copies (evenTree d k hd (by omega)) (.node m ch) =
      (List.ofFn (fun i => copies (evenTree d k hd (by omega)) (ch i))).sum := by
  have he : ∃ f : Fin d → Tree, evenTree d k hd (by omega) = .node d f := by
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst k; exact ⟨_, evenTree_star hd hd le_rfl⟩
    · exact ⟨_, evenTree_node hd h⟩
  obtain ⟨f,hf⟩ := he
  rw [hf, copies_node_split f hd, crossKeys_impossible hd hm]
  simp [score]

/-- Vacant capacities are placed at the front. All results are permutation invariant. -/
def pad (d : Nat) (xs : List Nat) : List Nat := List.replicate (d-xs.length) 0 ++ xs

/-- The exact optimization objective on a full vector of capacities. -/
def partitionScore (d : Nat) (hd : 2 ≤ d) (k : Nat) (xs : List Nat) : Nat :=
  (xs.map (Profile.evenCount d hd k)).sum +
    Profile.marks (xs.map (fun x => (Profile.evenCount d hd (k/d) x,
      Profile.evenCount d hd (k/d+1) x))) (k%d)

theorem partitionScore_perm {d k : Nat} (hd : 2 ≤ d) {xs ys : List Nat} (h : xs.Perm ys) :
    partitionScore d hd k xs = partitionScore d hd k ys :=
  congrArg₂ (· + ·) (natSum_perm (h.map _)) (Profile.marks_perm (h.map _) _)

theorem marks_vacant (r : Nat) (xs : List (Nat × Nat)) (b : Nat) :
    Profile.marks (List.replicate r (1,0) ++ xs) b = Profile.marks xs b := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih => cases b <;> simp [List.replicate_succ, ih]

theorem marks_zero_front (xs : List (Nat × Nat)) (b : Nat) :
    Profile.marks ((0,0) :: xs) b = 0 := by cases b <;> simp

theorem slot_even {d n : Nat} (hd : 2 ≤ d) (k : Nat) (hn : 0 < n) :
    slotCount (evenSlot d hd k) (evenTree d n hd hn) = Profile.evenCount d hd k n :=
  (sourceProfile_host hd k hn).symm.trans (sourceProfile_eq_evenCount _ _ _ _)

/-- Every positive root partition is realized by the join of its even children,
with absent capacities padded by zero for the arithmetic formula. -/
theorem realize_partition {d m k : Nat} (hd : 2 ≤ d) (hm : m ≤ d) (hk : 2 ≤ k)
    (x : Fin m → Nat) (hx : ∀ i, 0 < x i) :
    copies (evenTree d k hd (by omega)) (.node m (fun i => evenTree d (x i) hd (hx i))) =
      partitionScore d hd k (pad d (List.ofFn x)) := by
  have hpos : 0 < k := by omega
  have hzero : Profile.evenCount d hd k 0 = 0 := Profile.evenCount_past _ _ hpos
  have hs : ((pad d (List.ofFn x)).map (Profile.evenCount d hd k)).sum =
      (List.ofFn fun i => Profile.evenCount d hd k (x i)).sum := by
    simp [pad, hzero, map_ofFn_eq, natSum_append]
  unfold partitionScore
  rw [hs]
  by_cases hfull : m = d
  · subst m
    rw [copies_even_full_root hd hk]
    simp only [copies_even_eq_evenCount, slot_even, pad, List.length_ofFn, Nat.sub_self,
      List.replicate_zero, List.nil_append, map_ofFn_eq]
  have hmd : m < d := by omega
  by_cases hkd : k < d
  · rw [evenTree_star hd hk hkd.le, copies_star_root hk]
    have he : (fun i => copies (star k) (evenTree d (x i) hd (hx i))) =
        (fun i => Profile.evenCount d hd k (x i)) := by
      funext i
      simpa [← evenTree_star hd hk hkd.le] using copies_even_eq_evenCount hd hpos (hx i)
    simp [he, pad, map_ofFn_eq, Nat.div_eq_of_lt hkd, Nat.mod_eq_of_lt hkd, marks_vacant]
  · have hdk : d ≤ k := by omega
    rw [copies_even_underfull hd hdk hmd]
    simp only [copies_even_eq_evenCount]
    have hp : 0 < k/d := Nat.div_pos hdk (by omega)
    have h1 : Profile.evenCount d hd (k/d) 0 = 0 := Profile.evenCount_past _ _ hp
    have h2 : Profile.evenCount d hd (k/d+1) 0 = 0 := Profile.evenCount_past _ _ (by omega)
    have hpad : d-m = (d-m-1)+1 := by omega
    unfold pad
    rw [List.length_ofFn, hpad, List.replicate_succ]
    simp [h1, h2, marks_zero_front]

/-- Moving all omitted positions to the front gives the same unordered capacity partition. -/
def positives (xs : List Nat) : List Nat := xs.filter (fun x => 0 < x)

theorem positive_padding (xs : List Nat) : xs.Perm (pad xs.length (positives xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hle : (positives xs).length ≤ xs.length := List.length_filter_le _ xs
    cases x with
    | zero =>
      have hh : xs.length+1-(positives xs).length = (xs.length-(positives xs).length)+1 := by omega
      have hf : positives (0 :: xs) = positives xs := by simp [positives]
      unfold pad at ih ⊢
      rw [hf, List.length_cons, hh, List.replicate_succ]
      exact ih.cons 0
    | succ q =>
      simpa [pad, positives, Nat.add_sub_add_right] using
        (ih.cons (q+1)).trans List.perm_middle.symm

theorem positive_ofFn {m : Nat} (x : Fin m → Nat) (hx : ∀ i, 0 < x i) :
    positives (List.ofFn x) = List.ofFn x := by
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  simp [hx i]

@[simp] theorem positives_pad (d : Nat) (xs : List Nat) : positives (pad d xs) = positives xs := by
  simp [pad, positives, List.filter_replicate]

@[simp] theorem pad_sum (d : Nat) (xs : List Nat) : (pad d xs).sum = xs.sum := by
  simp [pad, natSum_append]

def NumericCriterion (d : Nat) (hd : 2 ≤ d) : Prop :=
  ∀ (xs : List Nat), xs.length = d → 2 ≤ (positives xs).length →
    ∀ k, 2 ≤ k → k ≤ xs.sum → partitionScore d hd k xs ≤ Profile.evenCount d hd k xs.sum

theorem partition_of_numeric {d : Nat} {hd : 2 ≤ d} (h : NumericCriterion d hd) :
    PartitionCriterion d hd := by
  intro m hm hmd x hx k hk
  let ch (i : Fin m) := evenTree d (x i) hd (hx i)
  have hl : leaves (.node m ch) = (List.ofFn x).sum := by
    change (List.ofFn fun i => leaves (ch i)).sum = _
    simp [ch]
  rw [← copies_node]
  by_cases h1 : k = 1
  · subst k
    simpa only [evenTree_one, copies_leaf, leaves_evenTree] using hl.le
  by_cases hkn : k ≤ (List.ofFn x).sum
  · have hk' : 2 ≤ k := by omega
    rw [realize_partition hd hmd hk' x hx, copies_even_eq_evenCount]
    have hh := h (pad d (List.ofFn x)) (by simp [pad]; omega)
      (by rw [positives_pad, positive_ofFn x hx, List.length_ofFn]; exact hm) k hk' (by simpa using hkn)
    simpa using hh
  · change copies (evenTree d k hd hk) (.node m ch) ≤ _
    rw [copies_eq_zero_of_lt (by rw [hl, leaves_evenTree]; omega :
        leaves (.node m ch) < leaves (evenTree d k hd hk))]
    exact Nat.zero_le _

theorem numeric_of_partition {d : Nat} {hd : 2 ≤ d} (h : PartitionCriterion d hd) :
    NumericCriterion d hd := by
  intro xs hdlen htwo k hk _
  let ys := positives xs
  let x := ys.get
  have hx : ∀ i : Fin ys.length, 0 < x i := by
    intro i
    have hm := ys.get_mem i
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hmd : ys.length ≤ d := hdlen ▸ List.length_filter_le _ xs
  have hxs : List.ofFn x = ys := by
    apply List.ext_getElem <;> simp [x, List.get_eq_getElem]
  have hp : xs.Perm (pad d ys) := by simpa only [← hdlen] using positive_padding xs
  have hsum : xs.sum = ys.sum := by simpa using natSum_perm hp
  have hh := h ys.length htwo hmd x hx k (by omega)
  rw [← copies_node, realize_partition hd hmd hk x hx, copies_even_eq_evenCount, hxs] at hh
  rw [partitionScore_perm hd hp, hsum]
  exact hh

theorem numeric_iff_partition (d : Nat) (hd : 2 ≤ d) :
    NumericCriterion d hd ↔ PartitionCriterion d hd := ⟨partition_of_numeric, numeric_of_partition⟩

/-- Conjecture 1.1 is exactly the all-arities numerical partition inequality, on
a length-d vector with at least two positive entries. -/
theorem finiteExtremality_iff_numeric :
    FiniteExtremality ↔ ∀ d (hd : 2 ≤ d), NumericCriterion d hd := by
  rw [finiteExtremality_iff_partitions]
  exact ⟨fun h d hd => numeric_of_partition (h d hd), fun h d hd => partition_of_numeric (h d hd)⟩

end
end Dary.Root
