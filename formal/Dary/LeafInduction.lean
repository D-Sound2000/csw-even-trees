import Dary.LeafPair
import Dary.LeafGrowth
import Dary.RootNumeric

namespace Dary.Root
noncomputable section

/-- The smaller columns available when proving a new target width. -/
def EarlierColumns (d : Nat) (hd : 2 ≤ d) (k : Nat) : Prop :=
  ∀ j (hj : 0 < j), j < k → ColumnExtremality d hd (evenTree d j hd hj)

/-- The only width-`k` comparisons still needed after replacing children by even hosts. -/
def EvenJoinsAt (d : Nat) (hd : 2 ≤ d) (k : Nat) (hk : 0 < k) : Prop :=
  ∀ (m : Nat) (_hm : 2 ≤ m), m ≤ d → ∀ (x : Fin m → Nat) (hx : ∀ i, 0 < x i),
    copies (evenTree d k hd hk) (.node m fun i => evenTree d (x i) hd (hx i)) ≤
      sourceColumn d hd (evenTree d k hd hk) (List.ofFn x).sum

/-- A root assignment asks either for the pattern itself or for an even child
of strictly smaller width. -/
theorem ingredient_bounded {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k) {q : Shape}
    (hq : some q ∈ ingredients (evenTree d k hd hk)) :
    ∃ j, ∃ hj : 0 < j, j ≤ k ∧ q = shape (evenTree d j hd hj) := by
  by_cases h1 : k = 1
  · subst k
    rw [evenTree_one] at hq
    exact ⟨1, by decide, le_rfl, by simpa [ingredients] using hq⟩
  by_cases hkd : k ≤ d
  · rw [evenTree_star hd (by omega) hkd] at hq
    simp only [star, ingredients, Finset.mem_insert, List.mem_toFinset, List.mem_ofFn,
      Option.some.injEq, reduceCtorEq, false_or] at hq
    rcases hq with hs | ⟨i,h⟩
    · exact ⟨k,hk,le_rfl,by rw [evenTree_star hd (by omega) hkd]; exact hs⟩
    · exact ⟨1,by decide,hk,by simpa using h.symm⟩
  have hdk : d < k := by omega
  rw [evenTree_node hd hdk] at hq
  simp only [ingredients, Finset.mem_insert, List.mem_toFinset, List.mem_ofFn,
    Option.some.injEq, reduceCtorEq, false_or] at hq
  rcases hq with hs | ⟨i,h⟩
  · exact ⟨k,hk,le_rfl,by rw [evenTree_node hd hdk]; exact hs⟩
  · exact ⟨_,branchSize_pos (by omega) hdk.le i,(branchSize_lt hd hdk i).le,h.symm⟩

/-- Structural induction on the actual host handles wholly-contained copies at
the same width; strictly smaller target columns handle every crossing copy. -/
theorem column_of_evenJoins {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k)
    (prior : EarlierColumns d hd k) (joins : EvenJoinsAt d hd k hk) :
    ColumnExtremality d hd (evenTree d k hd hk) := by
  intro t
  induction t with
  | leaf =>
    intro ht
    simp [sourceColumn, leaves]
  | node m ch ih =>
    intro ht
    let E (i : Fin m) := evenTree d (leaves (ch i)) hd (positive_leaves (ht.2.2 i))
    have hh : copies (evenTree d k hd hk) (.node m ch) ≤
        copies (evenTree d k hd hk) (.node m E) := by
      rw [copies_node, copies_node]
      apply score_mono
      intro a ha i
      cases hs : a i with
      | none => simp
      | some q =>
        have him := (mem_rootKeys.mp ha).1 i
        rw [hs] at him
        obtain ⟨j,hj,hjk,rfl⟩ := ingredient_bounded hd hk him
        rw [slotCount_some,slotCount_some]
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · simpa only [sourceColumn_positive d hd _ _ (positive_leaves (ht.2.2 i)),E] using
            ih i (ht.2.2 i)
        · simpa only [sourceColumn_positive d hd _ _ (positive_leaves (ht.2.2 i)),E] using
            prior j hj hlt (ch i) (ht.2.2 i)
    exact hh.trans (joins m ht.1 ht.2.1 (fun i => leaves (ch i))
      (fun i => positive_leaves (ht.2.2 i)))

/-- Strong induction on width licenses every use of earlier-column extremality.
A step may depend on smaller columns globally and only needs optimized joins
at its current width. Widths one and two are unconditional source-level bases. -/
theorem host_of_column_steps {d : Nat} (hd : 2 ≤ d)
    (steps : ∀ k (hk : 3 ≤ k), EarlierColumns d hd k → EvenJoinsAt d hd k (by omega)) :
    HostExtremality d hd := by
  have hall : ∀ k (hk : 0 < k), ColumnExtremality d hd (evenTree d k hd hk) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst k; intro t ht; simp [sourceColumn, positive_leaves ht]
      by_cases hk2 : k = 2
      · subst k; intro t ht
        rw [sourceColumn_positive _ _ _ _ (positive_leaves ht)]
        exact (extremality_two hd (positive_leaves ht) t ht rfl).le
      have prior : EarlierColumns d hd k := fun j hj hlt => ih j hlt hj
      exact column_of_evenJoins hd hk prior (steps k (by omega) prior)
  intro t ht k hk
  simpa only [sourceColumn_positive d hd _ _ (positive_leaves ht)] using hall k hk t ht

/-- The branch capacity vector is padded to length d and has at least two
positive entries. Widths exceeding the total vanish before this premise. -/
def NumericAt (d : Nat) (hd : 2 ≤ d) (k : Nat) : Prop :=
  ∀ (xs : List Nat), xs.length = d → 2 ≤ (positives xs).length → k ≤ xs.sum →
    partitionScore d hd k xs ≤ Profile.evenCount d hd k xs.sum

theorem evenJoins_of_numericAt {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (h : NumericAt d hd k) : EvenJoinsAt d hd k (by omega) := by
  intro m hm hmd x hx
  let ch (i : Fin m) := evenTree d (x i) hd (hx i)
  have hl : leaves (.node m ch) = (List.ofFn x).sum := by
    change (List.ofFn fun i => leaves (ch i)).sum = _
    simp [ch]
  have hs := ofFn_sum_pos (by omega : 0 < m) hx
  rw [sourceColumn_positive _ _ _ _ hs]
  by_cases hkn : k ≤ (List.ofFn x).sum
  · rw [realize_partition hd hmd hk x hx, copies_even_eq_evenCount]
    have hh := h (pad d (List.ofFn x)) (by simp [pad]; omega)
      (by rw [positives_pad, positive_ofFn x hx, List.length_ofFn]; exact hm)
      (by simpa using hkn)
    simpa using hh
  · change copies (evenTree d k hd _) (.node m ch) ≤ _
    rw [copies_eq_zero_of_lt (by rw [hl, leaves_evenTree]; exact Nat.lt_of_not_ge hkn :
      leaves (.node m ch) < leaves (evenTree d k hd (by omega)))]
    exact Nat.zero_le _

theorem host_of_numeric_steps {d : Nat} (hd : 2 ≤ d)
    (step : ∀ k, 3 ≤ k → EarlierColumns d hd k → NumericAt d hd k) :
    HostExtremality d hd :=
  host_of_column_steps hd (fun k hk h => evenJoins_of_numericAt hd (by omega) (step k hk h))

/-- Use the host leaf count as the outer measure and the sum of squared branch
capacities as the inner measure. This licenses smaller-total reductions in the
current width and score-preserving transfers at the same total. -/
theorem numericAt_by_descent {d k : Nat} (hd : 2 ≤ d)
    (step : ∀ (n e : Nat) (xs : List Nat), xs.length = d → 2 ≤ (positives xs).length →
      k ≤ n → xs.sum = n → (xs.map (fun x => x*x)).sum = e →
      (∀ ys : List Nat, ys.length = d → 2 ≤ (positives ys).length → k ≤ ys.sum →
        ys.sum < n → partitionScore d hd k ys ≤ Profile.evenCount d hd k ys.sum) →
      (∀ ys : List Nat, ys.length = d → 2 ≤ (positives ys).length → ys.sum = n →
        (ys.map (fun x => x*x)).sum < e →
        partitionScore d hd k ys ≤ Profile.evenCount d hd k n) →
      partitionScore d hd k xs ≤ Profile.evenCount d hd k n) : NumericAt d hd k := by
  have hall (n e : Nat) (xs : List Nat) (hl : xs.length = d)
      (hpos : 2 ≤ (positives xs).length) (hk : k ≤ n) (hn : xs.sum = n)
      (he : (xs.map (fun x => x*x)).sum = e) :
      partitionScore d hd k xs ≤ Profile.evenCount d hd k n := by
    induction n using Nat.strong_induction_on generalizing e xs with
    | h n ihn =>
      induction e using Nat.strong_induction_on generalizing xs with
      | h e ihe =>
        exact step n e xs hl hpos hk hn he
          (fun ys hyl hyp hyk hyn => ihn _ hyn _ ys hyl hyp hyk rfl rfl)
          (fun ys hyl hyp hyn hye => ihe _ hye ys hyl hyp hyn rfl)
  exact fun xs hl hpos hk => hall _ _ xs hl hpos hk rfl rfl

theorem finiteExtremality_of_numeric_steps
    (step : ∀ d (hd : 2 ≤ d) k, 3 ≤ k → EarlierColumns d hd k → NumericAt d hd k) :
    FiniteExtremality := by
  intro d n k hd hk _ T ht he
  subst n
  exact host_of_numeric_steps hd (step d hd) T ht k hk

end
end Dary.Root
