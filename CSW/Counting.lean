import CSW.Counts

/-!
# Counts across a host fork

Each pair of child selections either stays on one side or induces a fork.
For a fork pattern, two branch assignments coincide when its children have
the same shape. If their shapes differ, the assignments are disjoint.
-/

namespace CSW

def mass (xs : List α) (w : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => w x + mass tail w

theorem mass_append (xs ys : List α) (w : α → Nat) :
    mass (xs ++ ys) w = mass xs w + mass ys w := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]

theorem mass_map (xs : List α) (f : α → β) (w : β → Nat) :
    mass (xs.map f) w = mass xs (fun x => w (f x)) := by
  induction xs <;> simp [mass, *]

theorem mass_flatMap (xs : List α) (f : α → List β) (w : β → Nat) :
    mass (xs.flatMap f) w = mass xs (fun x => mass (f x) w) := by
  induction xs <;> simp [mass, mass_append, *]

theorem mass_add (xs : List α) (u v : α → Nat) :
    mass xs (fun x => u x + v x) = mass xs u + mass xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass, ih]; omega

theorem mass_const_mul (xs : List α) (c : Nat) (u : α → Nat) :
    mass xs (fun x => c * u x) = c * mass xs u := by
  induction xs <;> simp [mass, Nat.mul_add, *]

theorem mass_mul_const (xs : List α) (u : α → Nat) (c : Nat) :
    mass xs (fun x => u x * c) = mass xs u * c := by
  induction xs <;> simp [mass, Nat.add_mul, *]

private theorem countP_eq_mass (xs : List α) (p : α → Bool) :
    xs.countP p = mass xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.countP_cons, mass, h, ih, Nat.add_comm]

private def emptyWeight : Option Tree → Nat
  | none => 1
  | some _ => 0

private theorem emptyWeight_join (a b : Option Tree) :
    emptyWeight (joinRestriction a b) = emptyWeight a * emptyWeight b := by
  cases a <;> cases b <;> rfl

private theorem mass_empty (t : Tree) : mass (restrictions t) emptyWeight = 1 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [restrictions, mass_flatMap, mass_map, emptyWeight_join,
      mass_const_mul, hr, Nat.mul_one, hl]

def mark (p : Tree) (a : Option Tree) : Nat :=
  if CSW.matches p a then 1 else 0

theorem copies_eq_mass (p t : Tree) :
    copies p t = mass (restrictions t) (mark p) :=
  countP_eq_mass _ _

private theorem sameShape_left_congr {p q : Tree} (h : sameShape p q = true)
    (a : Tree) : sameShape p a = sameShape q a := by
  have h' : sameShape q p = true := by rw [sameShape_symm]; exact h
  cases hp : sameShape p a <;> cases hq : sameShape q a
  · rfl
  · have hpa := sameShape_trans h hq
    simp_all
  · have hqa := sameShape_trans h' hp
    simp_all
  · rfl

private def swapWeight (p q : Tree) : Nat := if sameShape p q then 0 else 1

private theorem mark_join (p q : Tree) (a b : Option Tree) :
    mark (.fork p q) (joinRestriction a b) =
      mark (.fork p q) a * emptyWeight b + emptyWeight a * mark (.fork p q) b +
      mark p a * mark q b + (swapWeight p q * mark q a) * mark p b := by
  cases a with
  | none => cases b <;> simp [mark, CSW.matches, emptyWeight, joinRestriction]
  | some a =>
    cases b with
    | none => simp [mark, CSW.matches, emptyWeight, joinRestriction]
    | some b =>
      by_cases e : sameShape p q = true
      · have ha := sameShape_left_congr e a
        have hb := sameShape_left_congr e b
        cases qa : sameShape q a <;> cases qb : sameShape q b <;>
          simp_all [swapWeight, mark, CSW.matches, emptyWeight, joinRestriction, sameShape]
      · have exclusive : ¬ (sameShape p a = true ∧ sameShape q a = true) := by
          intro ⟨pa, qa⟩
          apply e
          exact sameShape_trans pa (by rw [sameShape_symm]; exact qa)
        cases pa : sameShape p a <;> cases qa : sameShape q a <;>
          cases pb : sameShape p b <;> cases qb : sameShape q b <;>
          simp_all [swapWeight, mark, CSW.matches, emptyWeight, joinRestriction, sameShape]

/-- Two one-sided contributions plus one or two possible crossing assignments. -/
theorem copies_fork_fork (p q l r : Tree) :
    copies (.fork p q) (.fork l r) =
      copies (.fork p q) l + copies (.fork p q) r + copies p l * copies q r +
      (if sameShape p q then 0 else copies q l * copies p r) := by
  simp only [copies_eq_mass, restrictions, mass_flatMap, mass_map, mark_join,
    mass_add, mass_const_mul, mass_mul_const, mass_empty, Nat.mul_one, Nat.one_mul]
  cases h : sameShape p q <;> simp [swapWeight, h]

private theorem mark_leaf_join (a b : Option Tree) :
    mark .leaf (joinRestriction a b) =
      mark .leaf a * emptyWeight b + emptyWeight a * mark .leaf b := by
  cases a <;> cases b <;> simp [mark, CSW.matches, emptyWeight, joinRestriction, sameShape]

theorem copies_leaf (t : Tree) : copies .leaf t = leaves t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    rw [leaves, ← hl, ← hr]
    simp only [copies_eq_mass, restrictions, mass_flatMap, mass_map, mark_leaf_join,
      mass_add, mass_mul_const, mass_const_mul, mass_empty, Nat.mul_one, Nat.one_mul]

theorem count_one (t : Tree) : count 1 t = leaves t := by
  have h : evenTree 1 (by decide) = .leaf := by rw [evenTree]; simp
  simp [count, h, copies_leaf]

theorem copies_leaf_host (p : Tree) : copies p .leaf = if sameShape p .leaf then 1 else 0 := by
  cases p <;> rfl

theorem count_leaf_host (s : Nat) : count s .leaf = if s = 1 then 1 else 0 := by
  by_cases hs : 0 < s
  · by_cases h : s = 1
    · subst s
      simp [count_one, leaves]
    · have hshape : sameShape (evenTree s hs) .leaf = false := by
        cases e : sameShape (evenTree s hs) .leaf
        · rfl
        · have bad := leaves_eq_of_sameShape e
          simp only [leaves_evenTree, leaves] at bad
          exact False.elim (h bad)
      simp [count_pos hs, copies_leaf_host, hshape, h]
  · have h : s = 0 := by omega
    subst s
    simp [count]

theorem F_singleton_pattern (n : Nat) : F 1 n = n := by
  cases n with
  | zero => exact zero_host _
  | succ n => rw [balanced_count_pos (Nat.succ_pos _), count_one, leaves_evenTree]

theorem F_singleton_host (s : Nat) : F s 1 = if s = 1 then 1 else 0 := by
  have h : evenTree 1 (by decide) = .leaf := by rw [evenTree]; simp
  rw [balanced_count_pos (by decide : 0 < 1), h, count_leaf_host]

theorem count_fork_even (s : Nat) (hs : 0 < s) (l r : Tree) :
    count (2 * s) (.fork l r) =
      count (2 * s) l + count (2 * s) r + count s l * count s r := by
  have hpos : 0 < 2 * s := by omega
  have he : evenTree (2 * s) hpos = .fork (evenTree s hs) (evenTree s hs) := by
    rw [evenTree]
    split
    · omega
    · congr 1 <;> congr 1 <;> omega
  simp only [count, dif_pos hpos, dif_pos hs, he, copies_fork_fork,
    sameShape_refl, Bool.true_eq, if_true, Nat.add_zero]

theorem count_fork_odd (s : Nat) (hs : 0 < s) (l r : Tree) :
    count (2 * s + 1) (.fork l r) =
      count (2 * s + 1) l + count (2 * s + 1) r +
      count s l * count (s + 1) r + count (s + 1) l * count s r := by
  have hpos : 0 < 2 * s + 1 := by omega
  have hnext : 0 < s + 1 := by omega
  have he : evenTree (2 * s + 1) hpos =
      .fork (evenTree s hs) (evenTree (s + 1) hnext) := by
    rw [evenTree]
    split
    · omega
    · congr 1 <;> congr 1 <;> omega
  have hdiff : sameShape (evenTree s hs) (evenTree (s + 1) hnext) = false := by
    cases h : sameShape (evenTree s hs) (evenTree (s + 1) hnext)
    · rfl
    · have bad := leaves_eq_of_sameShape h
      simp only [leaves_evenTree] at bad
      omega
  simp only [count, dif_pos hpos, dif_pos hs, dif_pos hnext, he, copies_fork_fork, hdiff,
    Bool.false_eq_true, if_false]

theorem evenTree_fork_of_two_le (n : Nat) (hn : 2 ≤ n) :
    evenTree n (by omega) =
      .fork (evenTree (n / 2) (by omega)) (evenTree (n - n / 2) (by omega)) := by
  rw [evenTree]
  simp [show n ≠ 1 by omega]

theorem F_split_even_pattern (s n : Nat) (hs : 0 < s) (hn : 2 ≤ n) :
    F (2 * s) n = F (2 * s) (n / 2) + F (2 * s) (n - n / 2) +
      F s (n / 2) * F s (n - n / 2) := by
  simp only [balanced_count_pos (show 0 < n by omega),
    balanced_count_pos (show 0 < n / 2 by omega),
    balanced_count_pos (show 0 < n - n / 2 by omega),
    evenTree_fork_of_two_le n hn, count_fork_even s hs]

theorem F_split_odd_pattern (s n : Nat) (hs : 0 < s) (hn : 2 ≤ n) :
    F (2 * s + 1) n = F (2 * s + 1) (n / 2) + F (2 * s + 1) (n - n / 2) +
      F s (n / 2) * F (s + 1) (n - n / 2) +
      F (s + 1) (n / 2) * F s (n - n / 2) := by
  simp only [balanced_count_pos (show 0 < n by omega),
    balanced_count_pos (show 0 < n / 2 by omega),
    balanced_count_pos (show 0 < n - n / 2 by omega),
    evenTree_fork_of_two_le n hn, count_fork_odd s hs]

end CSW
