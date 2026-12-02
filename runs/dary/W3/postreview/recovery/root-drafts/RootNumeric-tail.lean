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
      simpa [positives, pad, hh, List.replicate_succ] using ih.cons 0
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
