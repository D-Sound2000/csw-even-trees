import Dary.RootSplit

namespace Dary.Root
noncomputable section
open Classical

theorem segregate_options {α : Type} (xs : List (Option α)) :
    xs.Perm (List.replicate (xs.length - (xs.filterMap id).length) none ++
      (xs.filterMap id).map some) := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have hl := List.length_filterMap_le id xs
    cases v with
    | none =>
      have hh : xs.length+1 - (xs.filterMap id).length = (xs.length - (xs.filterMap id).length)+1 := by omega
      simpa [hh, List.replicate_succ] using ih.cons none
    | some a =>
      simpa only [List.length_cons, List.filterMap_cons, id_eq, List.map_cons,
        Nat.add_sub_add_right] using (ih.cons (some a)).trans List.perm_middle.symm

/-- Equivalently, a crossing key is a distinct permutation of the target's
child shapes with the required number of empty slots. -/
theorem cross_iff_padded {m n : Nat} {f : Fin n → Tree} (hn : 2 ≤ n)
    (a : Fin m → Option Shape) :
    a ∈ crossKeys f m ↔ (List.ofFn a).Perm (List.replicate (m-n) none ++
      List.ofFn (fun i => some (shape (f i)))) := by
  rw [mem_crossKeys hn]
  constructor
  · intro h
    have hl : (word a).length = n := by simpa using h.length_eq
    have hh := segregate_options (List.ofFn a)
    change (List.ofFn a).Perm (List.replicate ((List.ofFn a).length - (word a).length) none ++
      (word a).map some) at hh
    rw [hl, List.length_ofFn] at hh
    apply hh.trans
    simpa only [map_ofFn_eq] using (h.map some).append_left (List.replicate (m-n) none)
  · intro h
    have he := h.filterMap id
    have hmap : (List.ofFn (fun i => some (shape (f i)))).filterMap id =
        List.ofFn (fun i => shape (f i)) := by
      rw [← map_ofFn_eq (fun i => shape (f i)) some]
      simp
    simpa only [List.filterMap_append, List.filterMap_replicate, id_eq, List.nil_append,
      hmap] using he

theorem crossKeys_impossible {m n : Nat} {f : Fin n → Tree} (hn : 2 ≤ n) (hm : m < n) :
    crossKeys f m = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  have hl := ((mem_crossKeys hn).mp ha).length_eq
  have hd := List.length_filterMap_le id (List.ofFn a)
  simp only [List.length_ofFn, word] at hl hd
  omega

def prepend {α : Type} {m : Nat} (v : α) (a : Fin m → α) : Fin (m+1) → α := Fin.cases v a

theorem prepend_inj {α : Type} {m : Nat} (v : α) : Function.Injective (@prepend α m v) := by
  intro a b h
  exact funext (fun i => by simpa [prepend] using congrFun h i.succ)

@[simp] theorem in_prepend {α : Type} {m : Nat} (v : α) (s : Finset (Fin m → α))
    (a : Fin (m+1) → α) :
    a ∈ s.image (prepend v) ↔ a 0 = v ∧ (fun i => a i.succ) ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    simpa [prepend] using hx
  · rintro ⟨h,hs⟩
    exact Finset.mem_image.mpr ⟨_, hs, funext (fun i => Fin.cases h.symm (fun j => by simp [prepend]) i)⟩

/-- All assignments of exactly b high slots; the low and high values
may themselves be optional shape classes. -/
def markKeys {α : Type} (lo hi : α) : (m b : Nat) → Finset (Fin m → α)
  | 0, 0 => {fun i => i.elim0}
  | 0, _+1 => ∅
  | n+1, 0 => by classical exact (markKeys lo hi n 0).image (prepend lo)
  | n+1, b+1 => by classical exact (markKeys lo hi n (b+1)).image (prepend lo) ∪
      (markKeys lo hi n b).image (prepend hi)

theorem mem_markKeys {α : Type} {lo hi : α} (hne : lo ≠ hi) {m b : Nat} (a : Fin m → α) :
    a ∈ markKeys lo hi m b ↔ (∀ i, a i = lo ∨ a i = hi) ∧ (List.ofFn a).count hi = b := by
  classical
  induction m generalizing b with
  | zero =>
    have ha : a = fun i : Fin 0 => i.elim0 := funext (fun i => i.elim0)
    cases b <;> simp [markKeys, ha]
  | succ n ih =>
    have hs : (∀ i, a i = lo ∨ a i = hi) ↔
        (a 0 = lo ∨ a 0 = hi) ∧ (∀ j : Fin n, a j.succ = lo ∨ a j.succ = hi) :=
      ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0,hj⟩ i => Fin.cases h0 hj i⟩
    rw [hs, List.ofFn_succ, List.count_cons]
    cases b with
    | zero =>
      simp only [markKeys, in_prepend, ih]
      by_cases hh : a 0 = hi
      · simp [hh, hne.symm]
      · simp [hh, and_assoc]
    | succ b =>
      simp only [markKeys, Finset.mem_union, in_prepend, ih]
      by_cases hh : a 0 = hi
      · simp [hh, hne.symm]
      · simp [hh, and_assoc]

theorem two_counts_length {α : Type} {lo hi : α} (hne : lo ≠ hi) (xs : List α)
    (h : ∀ x ∈ xs, x = lo ∨ x = hi) : xs.count lo + xs.count hi = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := ih (fun x hx => h x (by simp [hx]))
    obtain ha | ha := h a (by simp) <;> subst a <;>
      simp [List.count_cons, hne, hne.symm] at * <;> omega

theorem padded_two_iff {α : Type} {lo hi : α} (hne : lo ≠ hi) (xs : List α) {b : Nat}
    (hb : b ≤ xs.length) :
    xs.Perm (List.replicate (xs.length-b) lo ++ List.replicate b hi) ↔
    (∀ x ∈ xs, x = lo ∨ x = hi) ∧ xs.count hi = b := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      have ht := h.mem_iff.mp hx
      simp only [List.mem_append, List.mem_replicate] at ht
      exact ht.imp And.right And.right
    · simpa [List.count_append, List.count_replicate, hne] using h.count_eq hi
  · rintro ⟨hall,hhi⟩
    have hsum := two_counts_length hne xs hall
    apply List.perm_iff_count.mpr
    intro x
    by_cases hl : x = lo
    · subst x
      simp [List.count_append, List.count_replicate, hne.symm]
      omega
    by_cases hh : x = hi
    · subst x; simp [List.count_append, List.count_replicate, hne, hhi]
    have hn : x ∉ xs := fun hx => (hall x hx).elim hl hh
    simp [List.count_append, List.count_replicate, Ne.symm hl, Ne.symm hh, List.count_eq_zero.mpr hn]

theorem mem_markKeys_perm {α : Type} {lo hi : α} (hne : lo ≠ hi) {m b : Nat} (hb : b ≤ m)
    (a : Fin m → α) : a ∈ markKeys lo hi m b ↔
      (List.ofFn a).Perm (List.replicate (m-b) lo ++ List.replicate b hi) := by
  classical
  have hh := padded_two_iff hne (List.ofFn a) (b := b) (by simpa using hb)
  rw [mem_markKeys hne]
  rw [List.length_ofFn] at hh
  rw [hh]
  constructor
  · rintro ⟨h,hb'⟩
    exact ⟨fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact h i, hb'⟩
  · rintro ⟨h,hb'⟩
    exact ⟨fun i => h (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩), hb'⟩

theorem prepend_score {α : Type} (m : Nat) (w : Fin (m+1) → α → Nat)
    (s : Finset (Fin m → α)) (v : α) :
    sumSet (s.image (prepend v)) (fun a => prodSlots (m+1) (fun i => w i (a i))) =
    w 0 v * sumSet s (fun a => prodSlots m (fun i => w i.succ (a i))) := by
  classical
  rw [sumSet_image _ _ (prepend_inj v), mul_sumSet]
  rfl

/-- The duplicate-free assignment sum is precisely the marked polynomial coefficient. -/
theorem mark_score {α : Type} {lo hi : α} (hne : lo ≠ hi) (m b : Nat) (w : Fin m → α → Nat) :
    score (markKeys lo hi m b) (fun a i => w i (a i)) =
      Profile.marks (List.ofFn (fun i => (w i lo, w i hi))) b := by
  classical
  induction m generalizing b with
  | zero =>
    cases b with
    | zero => simp [score, markKeys, prodSlots]
    | succ b => simp [score, markKeys]
  | succ n ih =>
    cases b with
    | zero =>
      change sumSet _ _ = _
      rw [markKeys, prepend_score, List.ofFn_succ, Profile.marks_cons_zero]
      exact congrArg (w 0 lo * ·) (ih 0 (fun i => w i.succ))
    | succ b =>
      have hd : Disjoint ((markKeys lo hi n (b+1)).image (prepend lo))
          ((markKeys lo hi n b).image (prepend hi)) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact hne ((in_prepend _ _ _ |>.mp ha).1.symm.trans (in_prepend _ _ _ |>.mp hb).1)
      change sumSet _ _ = _
      rw [markKeys, sumSet_disjoint hd, prepend_score, prepend_score,
        List.ofFn_succ, Profile.marks_cons_succ]
      exact congrArg₂ (· + ·)
        (congrArg (w 0 lo * ·) (ih (b+1) (fun i => w i.succ)))
        (congrArg (w 0 hi * ·) (ih b (fun i => w i.succ)))

end
end Dary.Root
