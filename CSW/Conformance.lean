import CSW.Tree

/-!
An independent interpretation of the enumeration in `Tree.lean`.
A subset of the individual leaf positions is its Boolean characteristic function.
Masks are the same choices written in the product structure of the host.
-/

namespace CSW.Subsets

/-- At a fork the tags distinguish positions even when the branches are isomorphic. -/
def LeafPos : Tree → Type
  | .leaf => Unit
  | .fork l r => Sum (LeafPos l) (LeafPos r)

/-- One independent yes/no decision per leaf position. -/
def Mask : Tree → Type
  | .leaf => Bool
  | .fork l r => Mask l × Mask r

def member : (t : Tree) → Mask t → LeafPos t → Bool
  | .leaf, b, _ => b
  | .fork l _, m, .inl i => member l m.1 i
  | .fork _ r, m, .inr j => member r m.2 j

def ofCharacteristic : (t : Tree) → (LeafPos t → Bool) → Mask t
  | .leaf, f => f ()
  | .fork l r, f =>
    (ofCharacteristic l (fun i => f (.inl i)), ofCharacteristic r (fun j => f (.inr j)))

theorem member_ofCharacteristic : ∀ (t : Tree) (f : LeafPos t → Bool) (i : LeafPos t),
    member t (ofCharacteristic t f) i = f i
  | .leaf, _, () => rfl
  | .fork l _, f, .inl i => member_ofCharacteristic l (fun j => f (.inl j)) i
  | .fork _ r, f, .inr i => member_ofCharacteristic r (fun j => f (.inr j)) i

theorem ofCharacteristic_member : ∀ (t : Tree) (m : Mask t),
    ofCharacteristic t (member t m) = m
  | .leaf, _ => rfl
  | .fork l r, (a, b) => by
    change (ofCharacteristic l (member l a), ofCharacteristic r (member r b)) = (a, b)
    rw [ofCharacteristic_member l a, ofCharacteristic_member r b]

/-- Every set of leaf positions, expressed as a predicate, has a unique mask. -/
theorem unique_mask_for_set (t : Tree) (S : LeafPos t → Prop) :
    ∃ m : Mask t, (∀ i, member t m i = true ↔ S i) ∧
      ∀ b : Mask t, (∀ i, member t b i = true ↔ S i) → b = m := by
  classical
  refine ⟨ofCharacteristic t (fun i => decide (S i)), ?_, ?_⟩
  · intro i
    simp [member_ofCharacteristic]
  · intro b hb
    rw [← ofCharacteristic_member t b]
    apply congrArg (ofCharacteristic t)
    funext i
    exact Bool.eq_iff_iff.mpr ((hb i).trans decide_eq_true_iff.symm)

def positions : (t : Tree) → List (LeafPos t)
  | .leaf => [()]
  | .fork l r => (positions l).map Sum.inl ++ (positions r).map Sum.inr

theorem mem_positions : ∀ (t : Tree) (i : LeafPos t), i ∈ positions t
  | .leaf, () => by simp [positions]
  | .fork l _, .inl i => List.mem_append_left _ (List.mem_map_of_mem (mem_positions l i))
  | .fork _ r, .inr j => List.mem_append_right _ (List.mem_map_of_mem (mem_positions r j))

theorem nodup_positions : ∀ t, (positions t).Nodup
  | .leaf => by simp [positions]
  | .fork l r => by
    apply List.pairwise_append.mpr
    constructor
    · apply List.Pairwise.map _ _ (nodup_positions l)
      intro _ _ h eq
      exact h (Sum.inl.inj eq)
    constructor
    · apply List.Pairwise.map _ _ (nodup_positions r)
      intro _ _ h eq
      exact h (Sum.inr.inj eq)
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem length_positions (t : Tree) : (positions t).length = leaves t := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp [positions, leaves, il, ir]

def allMasks : (t : Tree) → List (Mask t)
  | .leaf => [false, true]
  | .fork l r => (allMasks l).flatMap fun a => (allMasks r).map fun b => (a, b)

theorem mem_allMasks : ∀ (t : Tree) (m : Mask t), m ∈ allMasks t
  | .leaf, b => by cases b <;> simp [allMasks]
  | .fork l r, (a, b) =>
    List.mem_flatMap.mpr ⟨a, mem_allMasks l a, List.mem_map.mpr ⟨b, mem_allMasks r b, rfl⟩⟩

theorem nodup_allMasks : ∀ t, (allMasks t).Nodup
  | .leaf => by change [false, true].Nodup; simp
  | .fork l r => by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.Pairwise.map _ _ (nodup_allMasks r)
      intro _ _ h eq
      exact h (congrArg Prod.snd eq)
    · apply List.Pairwise.imp _ (nodup_allMasks l)
      intro a a' h p hp q hq eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact h (congrArg Prod.fst eq)

/-- Restrict one specified subset. A one-sided occupied fork disappears. -/
def restrictMask : (t : Tree) → Mask t → Option Tree
  | .leaf, false => none
  | .leaf, true => some .leaf
  | .fork l r, (a, b) => joinRestriction (restrictMask l a) (restrictMask r b)

/-- Independent rules for the induced rooted subtree. The root of a two-sided
selection is a branching vertex. The parent of a one-sided selection is suppressed. -/
inductive Induces : (t : Tree) → Mask t → Option Tree → Prop where
  | absent : Induces .leaf false none
  | present : Induces .leaf true (some .leaf)
  | empty {l r a b} : Induces l a none → Induces r b none →
      Induces (.fork l r) (a, b) none
  | onlyLeft {l r a b s} : Induces l a (some s) → Induces r b none →
      Induces (.fork l r) (a, b) (some s)
  | onlyRight {l r a b s} : Induces l a none → Induces r b (some s) →
      Induces (.fork l r) (a, b) (some s)
  | both {l r a b s u} : Induces l a (some s) → Induces r b (some u) →
      Induces (.fork l r) (a, b) (some (.fork s u))

theorem Induces.evaluates {t m s} (h : Induces t m s) : restrictMask t m = s := by
  induction h <;> simp [restrictMask, joinRestriction, *]

private theorem combine_induced {l r a b s u} (hl : Induces l a s) (hr : Induces r b u) :
    Induces (.fork l r) (a, b) (joinRestriction s u) := by
  cases s <;> cases u
  · exact .empty hl hr
  · exact .onlyRight hl hr
  · exact .onlyLeft hl hr
  · exact .both hl hr

theorem restrictMask_induces : ∀ t (m : Mask t), Induces t m (restrictMask t m)
  | .leaf, false => .absent
  | .leaf, true => .present
  | .fork l r, (a, b) => combine_induced (restrictMask_induces l a) (restrictMask_induces r b)

theorem induces_iff {t m s} : Induces t m s ↔ restrictMask t m = s :=
  ⟨Induces.evaluates, fun h => h ▸ restrictMask_induces t m⟩

/-- The original list contains exactly the restrictions of the distinct masks, in order. -/
theorem restrictions_eq_map (t : Tree) :
    restrictions t = (allMasks t).map (restrictMask t) := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    simp only [restrictions, il, ir, allMasks, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def, restrictMask]

/-- Count the selected distinct leaf positions, independently of the restriction operation. -/
def subsetCard (t : Tree) (m : Mask t) : Nat := (positions t).countP (member t m)

private def restrictionSize : Option Tree → Nat
  | none => 0
  | some t => leaves t

private theorem join_size (a b : Option Tree) :
    restrictionSize (joinRestriction a b) = restrictionSize a + restrictionSize b := by
  cases a <;> cases b <;> simp [restrictionSize, joinRestriction, leaves]

theorem restriction_size : ∀ (t : Tree) (m : Mask t),
    restrictionSize (restrictMask t m) = subsetCard t m
  | .leaf, b => by cases b <;> decide
  | .fork l r, (a, b) => by
    rw [restrictMask, join_size, restriction_size l a, restriction_size r b]
    simp only [subsetCard, positions, List.countP_append, List.countP_map]
    rfl

theorem card_of_match (p t : Tree) (m : Mask t) (h : CSW.matches p (restrictMask t m) = true) :
    subsetCard t m = leaves p := by
  have hc := restriction_size t m
  cases hv : restrictMask t m with
  | none => simp [hv, CSW.matches] at h
  | some s =>
    have hs : sameShape p s = true := by simpa [hv, CSW.matches] using h
    have hc' : leaves s = subsetCard t m := by simpa [hv, restrictionSize] using hc
    exact hc'.symm.trans (leaves_eq_of_sameShape hs).symm

theorem copies_eq_mask_count (p t : Tree) :
    copies p t = (allMasks t).countP (fun m => CSW.matches p (restrictMask t m)) := by
  unfold copies
  rw [restrictions_eq_map, List.countP_map]
  rfl

theorem subsetCard_le (t : Tree) (m : Mask t) : subsetCard t m ≤ leaves t := by
  rw [← length_positions]
  exact List.countP_le_length

theorem copies_eq_zero_of_lt (p t : Tree) (h : leaves t < leaves p) : copies p t = 0 := by
  rw [copies_eq_mask_count, List.countP_eq_zero]
  intro m _ hm
  have hc := card_of_match p t m hm
  have hle := subsetCard_le t m
  omega

def copySubsets (p t : Tree) : List (Mask t) :=
  (allMasks t).filter fun m => (subsetCard t m == leaves p) && CSW.matches p (restrictMask t m)

theorem nodup_copySubsets (p t : Tree) : (copySubsets p t).Nodup :=
  List.Pairwise.filter _ (nodup_allMasks t)

theorem mem_copySubsets_iff (p t : Tree) (m : Mask t) :
    m ∈ copySubsets p t ↔ subsetCard t m = leaves p ∧
      ∃ s, Induces t m (some s) ∧ sameShape p s = true := by
  simp only [copySubsets, List.mem_filter, mem_allMasks, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, hm⟩
    cases hs : restrictMask t m with
    | none => simp [hs, CSW.matches] at hm
    | some s =>
      exact ⟨hc, s, induces_iff.mpr hs, by simpa [hs, CSW.matches] using hm⟩
  · rintro ⟨hc, s, hi, hm⟩
    exact ⟨hc, by simpa [hi.evaluates, CSW.matches] using hm⟩

/-- The number from the conjecture is the cardinality of the size-|p| leaf
subsets whose induced shape is p. Completeness and distinctness of the masks
are `mem_allMasks` and `nodup_allMasks`. -/
theorem copies_eq_subset_cardinality (p t : Tree) :
    copies p t = (copySubsets p t).length := by
  unfold copySubsets
  rw [copies_eq_mask_count, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro m _
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h => ⟨card_of_match p t m h, h⟩, And.right⟩

section Representatives

/-- Replacing the pattern by another ordering of its children preserves the count. -/
theorem copies_congr_pattern {p q : Tree} (h : sameShape p q = true) (t : Tree) :
    copies p t = copies q t := by
  apply List.countP_congr
  intro s _
  cases s with
  | none => rfl
  | some u =>
    change sameShape p u = true ↔ sameShape q u = true
    have h' : sameShape q p = true := by rw [sameShape_symm q p, h]
    exact ⟨sameShape_trans h', sameShape_trans h⟩

private def Related : Option Tree → Option Tree → Prop
  | none, none => True
  | some s, some u => sameShape s u = true
  | _, _ => False

private theorem related_refl (s : Option Tree) : Related s s := by
  cases s <;> simp [Related, sameShape_refl]

private theorem related_join {a b c d : Option Tree} (h : Related a b) (k : Related c d) :
    Related (joinRestriction a c) (joinRestriction b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Related, joinRestriction, sameShape_fork_iff]

private theorem related_swap (a b : Option Tree) :
    Related (joinRestriction a b) (joinRestriction b a) := by
  cases a <;> cases b <;> simp [Related, joinRestriction, sameShape_refl, sameShape_fork_swap]

private theorem matches_related (p : Tree) {a b : Option Tree} (h : Related a b) :
    CSW.matches p a = CSW.matches p b := by
  cases a <;> cases b <;> try exact False.elim h
  · rfl
  · rename_i u v
    apply Bool.eq_iff_iff.mpr
    have hvu : sameShape v u = true := by rw [sameShape_symm v u]; exact h
    exact ⟨fun hp => sameShape_trans hp h, fun hp => sameShape_trans hp hvu⟩

/-- Finite sums make it possible to transpose the two independent child selections. -/
private def sumAt : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: as, f => f a + sumAt as f

private theorem sumAt_zero (xs : List α) : sumAt xs (fun _ => 0) = 0 := by
  induction xs <;> simp [sumAt, *]

private theorem sumAt_add (xs : List α) (f g : α → Nat) :
    sumAt xs (fun x => f x + g x) = sumAt xs f + sumAt xs g := by
  induction xs <;> simp [sumAt, *, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem sumAt_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumAt xs (fun x => sumAt ys (f x)) =
    sumAt ys (fun y => sumAt xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumAt, sumAt_zero]
  | cons x xs ih => simp only [sumAt, sumAt_add, ih]

private theorem sumAt_append (xs ys : List α) (f : α → Nat) :
    sumAt (xs ++ ys) f = sumAt xs f + sumAt ys f := by
  induction xs <;> simp [sumAt, *, Nat.add_assoc]

private theorem sumAt_map (xs : List α) (g : α → β) (f : β → Nat) :
    sumAt (xs.map g) f = sumAt xs (fun x => f (g x)) := by
  induction xs <;> simp [sumAt, *]

private theorem sumAt_flatMap (xs : List α) (g : α → List β) (f : β → Nat) :
    sumAt (xs.flatMap g) f = sumAt xs (fun x => sumAt (g x) f) := by
  induction xs <;> simp [sumAt, *, sumAt_append]

private theorem countP_eq_sumAt (xs : List α) (f : α → Bool) :
    xs.countP f = sumAt xs (fun x => if f x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons, sumAt, ih, Nat.add_comm]

private def weight (t : Tree) (f : Option Tree → Nat) : Nat := sumAt (restrictions t) f

private theorem weight_fork (l r : Tree) (f : Option Tree → Nat) :
    weight (.fork l r) f = weight l (fun a => weight r (fun b => f (joinRestriction a b))) := by
  simp only [weight, restrictions, sumAt_flatMap, sumAt_map]

private def SameWeights (t u : Tree) : Prop :=
  ∀ f : Option Tree → Nat, (∀ {a b}, Related a b → f a = f b) → weight t f = weight u f

private theorem sameWeights_fork {l l' r r' : Tree} (hl : SameWeights l l') (hr : SameWeights r r') :
    SameWeights (.fork l r) (.fork l' r') := by
  intro f hf
  rw [weight_fork, weight_fork]
  calc
    _ = weight l' (fun a => weight r (fun b => f (joinRestriction a b))) := by
      apply hl
      intro a a' h
      apply congrArg (weight r)
      funext b
      exact hf (related_join h (related_refl b))
    _ = _ := by
      apply congrArg (weight l')
      funext a
      apply hr
      intro b b' h
      exact hf (related_join (related_refl a) h)

private theorem sameWeights_swap (l r : Tree) : SameWeights (.fork l r) (.fork r l) := by
  intro f hf
  rw [weight_fork, weight_fork]
  unfold weight
  rw [sumAt_swap]
  apply congrArg (sumAt (restrictions r))
  funext b
  apply congrArg (sumAt (restrictions l))
  funext a
  exact hf (related_swap a b)

private theorem sameWeights_of_shape (t : Tree) : ∀ u, sameShape t u = true → SameWeights t u := by
  induction t with
  | leaf =>
    intro u h
    cases u with
    | leaf => exact fun _ _ => rfl
    | fork => simp [sameShape] at h
  | fork l r il ir =>
    intro u h
    cases u with
    | leaf => simp [sameShape] at h
    | fork c d =>
      rcases sameShape_fork_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact sameWeights_fork (il c hl) (ir d hr)
      · intro f hf
        exact (sameWeights_fork (il d hl) (ir c hr) f hf).trans (sameWeights_swap d c f hf)

/-- Counts descend to unordered isomorphism classes of hosts as well as patterns. -/
theorem copies_congr_host (p : Tree) {t u : Tree} (h : sameShape t u = true) :
    copies p t = copies p u := by
  unfold copies
  rw [countP_eq_sumAt, countP_eq_sumAt]
  apply sameWeights_of_shape t u h
  intro a b hab
  rw [matches_related p hab]

end Representatives

section FrozenControls

private def two : Tree := .fork .leaf .leaf
private def three : Tree := .fork .leaf two
private def four : Tree := .fork two two
private def combFour : Tree := .fork .leaf three
private def five : Tree := .fork two three
private def six : Tree := .fork three three

example : copies three five = 10 := by decide
example : copies four four = 1 := by decide
example : copies four combFour = 0 := by decide
example : copies four five = 3 := by decide
example : copies five (.fork (.fork two .leaf) two) = 1 := by decide
example : copies five six = 6 := by decide
example : copies four six = 9 := by decide
example : copies four (.fork two four) = 7 := by decide
example : copies two four = 6 ∧ copies two combFour = 6 := by decide

end FrozenControls
end CSW.Subsets
