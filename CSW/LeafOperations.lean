import CSW.Counting

/-!
# Multiple choices at a leaf and deletion of a leaf

The weight of a restriction may be any natural number. Linearity lets us
prove the identities for all weights simultaneously by induction on the host.
-/

namespace CSW

namespace LeafOps

def size : Option Tree → Nat
  | none => 0
  | some t => leaves t

theorem size_join (a b : Option Tree) :
    size (joinRestriction a b) = size a + size b := by
  cases a <;> cases b <;> simp [size, joinRestriction, leaves]

def weigh (t : Tree) (w : Option Tree → Nat) := mass (restrictions t) w

theorem weigh_leaf (w : Option Tree → Nat) :
    weigh .leaf w = w none + w (some .leaf) := by simp [weigh, restrictions, mass]

theorem weigh_fork (l r : Tree) (w : Option Tree → Nat) :
    weigh (.fork l r) w = weigh l (fun a => weigh r (fun b => w (joinRestriction a b))) := by
  simp only [weigh, restrictions, mass_flatMap, mass_map]

theorem weigh_add (t : Tree) (f g : Option Tree → Nat) :
    weigh t (fun x => f x + g x) = weigh t f + weigh t g :=
  mass_add _ _ _

theorem weigh_const_mul (t : Tree) (c : Nat) (f : Option Tree → Nat) :
    weigh t (fun x => c * f x) = c * weigh t f :=
  mass_const_mul _ _ _

private theorem mass_mono (xs : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h a) ih

theorem weigh_mono (t : Tree) (f g : Option Tree → Nat) (h : ∀ x, f x ≤ g x) :
    weigh t f ≤ weigh t g := mass_mono _ _ _ h

private theorem mark_size (p : Tree) (a : Option Tree) :
    size a * mark p a = leaves p * mark p a := by
  cases a with
  | none => simp [mark, CSW.matches]
  | some a =>
    cases h : sameShape p a
    · simp [mark, CSW.matches, h]
    · simp [mark, CSW.matches, h, size, leaves_eq_of_sameShape h]

private theorem mark_pow (p : Tree) (a : Option Tree) :
    2 ^ size a * mark p a = 2 ^ leaves p * mark p a := by
  cases a with
  | none => simp [mark, CSW.matches]
  | some a =>
    cases h : sameShape p a
    · simp [mark, CSW.matches, h]
    · simp [mark, CSW.matches, h, size, leaves_eq_of_sameShape h]

/-- Keep the first u leaf positions single and replace all the others by cherries. -/
def expand : Tree → Nat → Tree
  | .leaf, 0 => .fork .leaf .leaf
  | .leaf, _ + 1 => .leaf
  | .fork l r, u => .fork (expand l (min u (leaves l))) (expand r (u - leaves l))

theorem leaves_expand (t : Tree) (u : Nat) (hu : u ≤ leaves t) :
    leaves (expand t u) + u = 2 * leaves t := by
  induction t generalizing u with
  | leaf =>
    change u ≤ 1 at hu
    cases u with
    | zero => decide
    | succ u =>
      have : u = 0 := by omega
      subst u
      decide
  | fork l r il ir =>
    simp only [leaves] at hu ⊢
    have hl := il (min u (leaves l)) (by omega)
    have hr := ir (u - leaves l) (by omega)
    simp only [expand, leaves]
    omega

theorem weigh_expand (t : Tree) (u : Nat) (hu : u ≤ leaves t) (w : Option Tree → Nat) :
    weigh t (fun a => 2 ^ size a * w a) ≤ 2 ^ u * weigh (expand t u) w := by
  induction t generalizing u w with
  | leaf =>
    change u ≤ 1 at hu
    cases u with
    | zero =>
      simp only [expand, weigh_leaf, weigh_fork, joinRestriction, size, leaves, Nat.pow_zero,
        Nat.pow_one, Nat.one_mul]
      omega
    | succ u =>
      have : u = 0 := by omega
      subst u
      simp only [expand, weigh_leaf, size, leaves, Nat.pow_zero, Nat.pow_one, Nat.one_mul]
      omega
  | fork l r il ir =>
    simp only [leaves] at hu
    let a := min u (leaves l)
    let b := u - leaves l
    have ha : a ≤ leaves l := by dsimp [a]; omega
    have hb : b ≤ leaves r := by dsimp [b]; omega
    have hab : a + b = u := by dsimp [a, b]; omega
    calc
      _ = weigh l (fun x => 2 ^ size x * weigh r
          (fun y => 2 ^ size y * w (joinRestriction x y))) := by
        simp only [weigh_fork, size_join, Nat.pow_add, Nat.mul_assoc, weigh_const_mul]
      _ ≤ weigh l (fun x => 2 ^ size x * (2 ^ b * weigh (expand r b)
          (fun y => w (joinRestriction x y)))) := by
        apply weigh_mono
        intro x
        exact Nat.mul_le_mul_left _ (ir b hb _)
      _ ≤ 2 ^ a * weigh (expand l a)
          (fun x => 2 ^ b * weigh (expand r b) (fun y => w (joinRestriction x y))) :=
        il a ha _
      _ = _ := by
        rw [weigh_const_mul, ← Nat.mul_assoc, ← Nat.pow_add, hab]
        rw [expand, weigh_fork]

theorem copies_expand (p t : Tree) (u : Nat) (hu : u ≤ leaves t) :
    2 ^ leaves p * copies p t ≤ 2 ^ u * copies p (expand t u) := by
  have h := weigh_expand t u hu (mark p)
  simp only [mark_pow, weigh_const_mul] at h
  simpa only [copies_eq_mass, weigh] using h

theorem copies_le_attach (p t : Tree) : copies p t ≤ copies p (.fork t .leaf) := by
  cases p with
  | leaf => simp [copies_leaf, leaves]
  | fork p q => rw [copies_fork_fork]; omega

theorem weigh_mark (p t : Tree) : weigh t (mark p) = copies p t := (copies_eq_mass p t).symm

theorem mass_zero (xs : List α) : mass xs (fun _ => 0) = 0 := by
  induction xs <;> simp [mass, *]

theorem mass_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [mass, mass_zero]
  | cons x xs ih => simp only [mass, mass_add, ih]

theorem mass_le_length_mul (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : mass xs f ≤ xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have h1 := h a (by simp)
    have hr := ih (by intro x hx; exact h x (by simp [hx]))
    simp only [mass, List.length_cons, Nat.succ_mul]
    omega

def deletions : Tree → List (Option Tree)
  | .leaf => [none]
  | .fork l r =>
    (deletions l).map (fun d => joinRestriction d (some r)) ++
    (deletions r).map (fun d => joinRestriction (some l) d)

theorem length_deletions (t : Tree) : (deletions t).length = leaves t := by
  induction t <;> simp [deletions, leaves, *]

theorem size_deleted (t : Tree) (d : Option Tree) (h : d ∈ deletions t) :
    size d + 1 = leaves t := by
  induction t generalizing d with
  | leaf =>
    have hd : d = none := by simpa [deletions] using h
    subst d
    rfl
  | fork l r il ir =>
    simp only [deletions, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have h' := il u hu
      rw [size_join]
      change size u + leaves r + 1 = leaves l + leaves r
      omega
    · have h' := ir u hu
      rw [size_join]
      change leaves l + size u + 1 = leaves l + leaves r
      omega

def weighOpt : Option Tree → (Option Tree → Nat) → Nat
  | none, w => w none
  | some t, w => weigh t w

theorem weighOpt_join (a b : Option Tree) (w : Option Tree → Nat) :
    weighOpt (joinRestriction a b) w =
      weighOpt a (fun x => weighOpt b (fun y => w (joinRestriction x y))) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none =>
      apply congrArg (weigh a)
      funext x
      cases x <;> rfl
    | some b => exact weigh_fork a b w

def deletionWeigh (t : Tree) (w : Option Tree → Nat) :=
  mass (deletions t) (fun d => weighOpt d w)

theorem deletionWeigh_fork (l r : Tree) (w : Option Tree → Nat) :
    deletionWeigh (.fork l r) w =
      deletionWeigh l (fun x => weigh r (fun y => w (joinRestriction x y))) +
      weigh l (fun x => deletionWeigh r (fun y => w (joinRestriction x y))) := by
  simp only [deletionWeigh, deletions, mass_append, mass_map, weighOpt_join]
  congr 1
  exact mass_comm _ _ _

/-- Summing over all single-leaf deletions counts a successful restriction once
for each unselected position. The added size-weight counts each selected position. -/
theorem weighted_deletion_balance (t : Tree) (w : Option Tree → Nat) :
    deletionWeigh t w + weigh t (fun x => size x * w x) = leaves t * weigh t w := by
  induction t generalizing w with
  | leaf => simp [deletionWeigh, deletions, weighOpt, mass, weigh_leaf, size, leaves]
  | fork l r il ir =>
    let f := fun x y => w (joinRestriction x y)
    have left := il (fun x => weigh r (f x))
    have right : weigh l (fun x => deletionWeigh r (f x)) +
        weigh l (fun x => weigh r (fun y => size y * f x y)) =
        leaves r * weigh l (fun x => weigh r (f x)) := by
      rw [← weigh_add, ← weigh_const_mul]
      exact congrArg (weigh l) (funext fun x => ir (f x))
    dsimp only [f] at left right
    simp only [deletionWeigh_fork, weigh_fork, size_join, leaves, Nat.add_mul,
      weigh_add, weigh_const_mul]
    omega

theorem deletion_balance (p t : Tree) :
    deletionWeigh t (mark p) + leaves p * copies p t = leaves t * copies p t := by
  simpa only [mark_size, weigh_const_mul, weigh_mark] using weighted_deletion_balance t (mark p)

end LeafOps

/-- The integer form of the single-leaf deletion average, including zero support. -/
theorem deletion_average (s m : Nat) (hs : 0 < s)
    (ext : ∀ t : Tree, count s t ≤ F s (leaves t)) :
    (m + 1 - s) * F s (m + 1) ≤ (m + 1) * F s m := by
  by_cases hsn : s ≤ m + 1
  · by_cases hm : m = 0
    · subst m
      have h : s = 1 := by omega
      subst s
      simp [F_singleton_pattern]
    · let t := evenTree (m + 1) (Nat.succ_pos _)
      let p := evenTree s hs
      have ht : leaves t = m + 1 := leaves_evenTree _ _
      have hp : leaves p = s := leaves_evenTree _ _
      have hc : copies p t = F s (m + 1) := by
        rw [balanced_count_pos (Nat.succ_pos _), count_pos hs]
      have bound : LeafOps.deletionWeigh t (mark p) ≤ (m + 1) * F s m := by
        rw [← ht, ← LeafOps.length_deletions t]
        apply LeafOps.mass_le_length_mul
        intro d hd
        have size := LeafOps.size_deleted t d hd
        rw [ht] at size
        cases d with
        | none => simp only [LeafOps.size] at size; omega
        | some a =>
          have ha : leaves a = m := by simpa only [LeafOps.size, Nat.add_right_cancel_iff] using size
          change LeafOps.weigh a (mark (evenTree s hs)) ≤ F s m
          rw [LeafOps.weigh_mark, ← count_pos hs]
          simpa only [ha] using ext a
      have balance := LeafOps.deletion_balance p t
      rw [hp, ht, hc] at balance
      have eq : (m + 1 - s) * F s (m + 1) + s * F s (m + 1) =
          (m + 1) * F s (m + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hsn]
      omega
  · simp [Nat.sub_eq_zero_of_le (show m + 1 ≤ s by omega)]

theorem deletion_delta_upper (s m : Nat) (hs : 0 < s)
    (ext : ∀ t : Tree, count s t ≤ F s (leaves t)) :
    (m + 1) * (F s (m + 1) - F s m) ≤ s * F s (m + 1) := by
  have hav := deletion_average s m hs ext
  rw [Nat.mul_sub]
  by_cases hsn : s ≤ m + 1
  · have eq : (m + 1 - s) * F s (m + 1) + s * F s (m + 1) =
        (m + 1) * F s (m + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hsn]
    omega
  · have h := Nat.mul_le_mul_right (F s (m + 1)) (show m + 1 ≤ s by omega)
    omega

theorem full_lift (s m e : Nat) (hs : 0 < s) (hm : 0 < m) (he : e ≤ 1)
    (ext : ∀ t : Tree, count s t ≤ F s (leaves t)) :
    2 ^ s * F s m ≤ F s (2 * m + e) := by
  let t := evenTree m hm
  have ht : leaves t = m := leaves_evenTree _ _
  let b := LeafOps.expand t 0
  have hsize : leaves b = 2 * m := by
    simpa [b, ht] using LeafOps.leaves_expand t 0 (Nat.zero_le _)
  have c : 2 ^ s * F s m ≤ count s b := by
    simpa only [balanced_count_pos hm, count_pos hs, leaves_evenTree, Nat.pow_zero, Nat.one_mul,
      b, t] using LeafOps.copies_expand (evenTree s hs) t 0 (Nat.zero_le _)
  cases e with
  | zero => simpa [hsize] using Nat.le_trans c (ext b)
  | succ e =>
    have : e = 0 := by omega
    subst e
    have more : count s b ≤ count s (.fork b .leaf) := by
      simpa only [count_pos hs] using LeafOps.copies_le_attach (evenTree s hs) b
    simpa [leaves, hsize] using Nat.le_trans (Nat.le_trans c more) (ext (.fork b .leaf))

theorem partial_lift (s m e : Nat) (hs : 0 < s) (hm : 0 < m) (he : e ≤ 1)
    (ext : ∀ t : Tree, count s t ≤ F s (leaves t)) :
    2 ^ s * F s (m + 1) ≤ 2 ^ (2 - e) * F s (2 * m + e) := by
  let t := evenTree (m + 1) (Nat.succ_pos _)
  have ht : leaves t = m + 1 := leaves_evenTree _ _
  have hu : 2 - e ≤ leaves t := by omega
  let b := LeafOps.expand t (2 - e)
  have hsize : leaves b = 2 * m + e := by
    have h := LeafOps.leaves_expand t (2 - e) hu
    change leaves b + (2 - e) = 2 * leaves t at h
    omega
  have c : 2 ^ s * F s (m + 1) ≤ 2 ^ (2 - e) * count s b := by
    simpa only [balanced_count_pos (Nat.succ_pos m), count_pos hs, leaves_evenTree, b, t]
      using LeafOps.copies_expand (evenTree s hs) t (2 - e) hu
  exact Nat.le_trans c (Nat.mul_le_mul_left _ (by simpa [hsize] using ext b))

end CSW
