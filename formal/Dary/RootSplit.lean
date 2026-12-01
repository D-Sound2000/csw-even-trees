import Dary.RootWeights

namespace Dary.Root
noncomputable section
open Classical

abbrev decode {m : Nat} (a : Fin m → Option Shape) (i : Fin m) : Option Tree :=
  (a i).map Quotient.out

@[simp] theorem optShape_decode {m : Nat} (a : Fin m → Option Shape) (i : Fin m) :
    optShape (decode a i) = a i := by
  cases h : a i with
  | none => simp [decode, h, optShape]
  | some x => exact (by rw [decode, h]; exact congrArg some (shape_out x))

theorem mem_rootKeys_iff {m : Nat} {p : Tree} {a : Fin m → Option Shape} :
    a ∈ rootKeys p m ↔ rootShape a = some (shape p) := by
  simpa only [optShape_decode, matching, rootShape] using (covered (p := p) (decode a))

/-- The occupied entries of an assignment, in host position order. -/
def word {m : Nat} (a : Fin m → Option Shape) : List Shape := (List.ofFn a).filterMap id

theorem word_eq_map {m : Nat} (a : Fin m → Option Shape) :
    word a = (occupiedSlots (decode a)).map (fun i => shape ((decode a i).getD .leaf)) := by
  have h : ∀ l : List (Fin m),
      (l.map a).filterMap id = (l.filter (fun i => (decode a i).isSome)).map
        (fun i => shape ((decode a i).getD .leaf)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => cases hi : a i <;> simpa [decode, hi] using ih
  simpa only [map_ofFn_eq, id_eq, word, occupiedSlots] using h (List.ofFn id)

theorem matches_node_word {m n : Nat} (f : Fin n → Tree) (hn : 2 ≤ n) (a : Fin m → Option Shape) :
    a ∈ rootKeys (.node n f) m ↔ word a = [shape (.node n f)] ∨
      (word a).Perm (List.ofFn (fun i => shape (f i))) := by
  rw [mem_rootKeys_iff, word_eq_map]
  change optShape (restrictRoot (decode a)) = some (shape (.node n f)) ↔ _
  cases ho : occupiedSlots (decode a) with
  | nil =>
    have hn' : ¬ ([] : List Shape).Perm (List.ofFn fun i => shape (f i)) := by
      intro h; have := h.length_eq; simp at this; omega
    simp [restrictRoot, ho, optShape, hn']
  | cons i l =>
    cases l with
    | nil =>
      have hi : i ∈ occupiedSlots (decode a) := by simp [ho]
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (mem_occupiedSlots.mp hi)
      have hn' : ¬ [shape u].Perm (List.ofFn fun j => shape (f j)) := by
        intro h; have := h.length_eq; simp at this; omega
      simp [restrictRoot, ho, hu, optShape, hn']
    | cons j l =>
      let ch : Fin ((i :: j :: l).length) → Tree := fun k =>
        ((decode a ((i :: j :: l).get k)).getD .leaf)
      change optShape (restrictRoot (decode a)) = some (shape (.node n f)) ↔ _
      have hr : restrictRoot (decode a) = some (.node _ ch) := by simp [restrictRoot, ho, ch]
      rw [hr]
      change some (shape (.node _ ch)) = some (shape (.node n f)) ↔ _
      rw [Option.some.injEq, shape_eq_shape, node_shape_iff_perm]
      have hh : (List.ofFn fun k => shape (ch k)) =
          (i :: j :: l).map (fun k => shape ((decode a k).getD .leaf)) :=
        ofFn_get_map (i :: j :: l) (fun k => shape ((decode a k).getD .leaf))
      rw [hh]
      simp

@[simp] theorem mem_word {m : Nat} {a : Fin m → Option Shape} {q : Shape} :
    q ∈ word a ↔ ∃ i, a i = some q := by
  simp [word, List.mem_filterMap, List.mem_ofFn]

theorem word_empty_iff {m : Nat} {a : Fin m → Option Shape} :
    word a = [] ↔ ∀ i, a i = none := by
  constructor
  · intro he i
    cases hi : a i with
    | none => rfl
    | some q => have h : q ∈ word a := mem_word.mpr ⟨i,hi⟩; simp [he] at h
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp [h]

def point {m : Nat} (i : Fin m) (q : Shape) (j : Fin m) : Option Shape :=
  if j = i then some q else none

theorem point_inj {m : Nat} (q : Shape) : Function.Injective (fun i : Fin m => point i q) := by
  intro i j he
  by_contra hn
  have hv := congrFun he i
  simp [point, hn] at hv

theorem word_point_iff {m : Nat} (a : Fin m → Option Shape) (q : Shape) :
    word a = [q] ↔ ∃ i, a = point i q := by
  induction m with
  | zero => simp [word]
  | succ n ih =>
    let tail := fun i : Fin n => a i.succ
    have hlen : word a = match a 0 with
      | none => word tail
      | some x => x :: word tail := by
      cases h : a 0 <;> simp [word, List.ofFn_succ, h, tail]
    constructor
    · intro hw
      rw [hlen] at hw
      cases he : a 0 with
      | none =>
        rw [he] at hw
        obtain ⟨i, hi⟩ := (ih tail).mp hw
        refine ⟨i.succ, funext (fun j => Fin.cases ?_ (fun t => ?_) j)⟩
        · simp [point, he, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
        · simpa [tail, point] using congrFun hi t
      | some x =>
        rw [he] at hw
        obtain ⟨hx,hl⟩ := List.cons.inj hw
        subst x
        refine ⟨0, funext (fun j => Fin.cases ?_ (fun t => ?_) j)⟩
        · simp [point, he]
        · simpa [point, tail] using (word_empty_iff.mp hl t)
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change word (point 0 q : Fin (n+1) → _) = [q]
        have hz : word (fun i : Fin n => point (0 : Fin (n+1)) q i.succ) = [] :=
          word_empty_iff.mpr (fun i => by simp [point, Fin.succ_ne_zero])
        simp only [word, List.ofFn_succ, point, ite_true, List.filterMap_cons,
          id_eq, Option.elimM, List.cons.injEq] at hz ⊢
        simpa [Fin.succ_ne_zero] using hz
      · change word (point j.succ q) = [q]
        have hh := (ih (point j q)).mpr ⟨j,rfl⟩
        simpa [word, List.ofFn_succ, point] using hh

def insideKeys (p : Tree) (m : Nat) : Finset (Fin m → Option Shape) := by
  classical exact (List.ofFn (fun i : Fin m => point i (shape p))).toFinset

@[simp] theorem mem_insideKeys {m : Nat} {p : Tree} {a : Fin m → Option Shape} :
    a ∈ insideKeys p m ↔ word a = [shape p] := by
  classical
  rw [word_point_iff]
  simp only [insideKeys, List.mem_toFinset, List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨i,h.symm⟩, fun ⟨i,h⟩ => ⟨i,h.symm⟩⟩

/-- Distinct crossing assignments are precisely the arrangements of the
target children in the occupied host slots. Equal target shapes are a single
entry value, regardless of the number of isomorphisms witnessing a match. -/
def crossKeys {n : Nat} (f : Fin n → Tree) (m : Nat) : Finset (Fin m → Option Shape) := by
  classical exact (rootKeys (.node n f) m).filter (fun a =>
    (word a).Perm (List.ofFn (fun i => shape (f i))))

@[simp] theorem mem_crossKeys {m n : Nat} {f : Fin n → Tree} (hn : 2 ≤ n) {a : Fin m → Option Shape} :
    a ∈ crossKeys f m ↔ (word a).Perm (List.ofFn (fun i => shape (f i))) := by
  classical rw [crossKeys, Finset.mem_filter, matches_node_word f hn]
  exact ⟨And.right, fun h => ⟨Or.inr h, h⟩⟩

theorem keys_decompose {n : Nat} (f : Fin n → Tree) (hn : 2 ≤ n) (m : Nat) :
    rootKeys (.node n f) m = insideKeys (.node n f) m ∪ crossKeys f m := by
  classical ext a
  rw [Finset.mem_union, mem_insideKeys, mem_crossKeys hn, matches_node_word f hn]

theorem disjoint_keys {m n : Nat} (f : Fin n → Tree) (hn : 2 ≤ n) :
    Disjoint (insideKeys (.node n f) m) (crossKeys f m) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hl := ((mem_crossKeys hn).mp hb).length_eq
  rw [mem_insideKeys.mp ha] at hl
  simp at hl
  omega

theorem prodSlots_all_one (m : Nat) : prodSlots m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ n ih => simp [prodSlots, ih]

theorem prodSlots_one_point {m : Nat} (i : Fin m) (c : Fin m → Nat) :
    prodSlots m (fun j => if j = i then c j else 1) = c i := by
  induction m with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prodSlots, prodSlots_all_one, Fin.succ_ne_zero]
    · simpa [prodSlots] using ih j (fun t => c t.succ)

theorem point_weight {m : Nat} (p : Tree) (ch : Fin m → Tree) (i : Fin m) :
    prodSlots m (fun j => slotCount (point i (shape p) j) (ch j)) = copies p (ch i) := by
  have hh : (fun j => slotCount (point i (shape p) j) (ch j)) =
      (fun j => if j = i then copies p (ch j) else 1) := by
    funext j; by_cases h : j = i <;> simp [point, h]
  rw [hh, prodSlots_one_point]

theorem inside_weight {m : Nat} (p : Tree) (ch : Fin m → Tree) :
    score (insideKeys p m) (fun a i => slotCount (a i) (ch i)) =
    (List.ofFn fun i => copies p (ch i)).sum := by
  classical
  have hn : (List.ofFn (fun i : Fin m => point i (shape p))).Nodup := by
    simpa only [map_ofFn_eq, id_eq] using (nodup_finIndices m).map (point_inj (shape p))
  change sumSet _ _ = _
  rw [insideKeys, sumSet_toFinset _ hn, map_ofFn_eq]
  simp only [point_weight]

/-- Exact sum of contained copies and distinct crossing assignments. -/
theorem copies_node_split {m n : Nat} (f : Fin n → Tree) (hn : 2 ≤ n) (ch : Fin m → Tree) :
    copies (.node n f) (.node m ch) =
    (List.ofFn (fun i => copies (.node n f) (ch i))).sum +
      score (crossKeys f m) (fun a i => slotCount (a i) (ch i)) := by
  rw [copies_node, keys_decompose f hn]
  change sumSet _ _ = _
  rw [sumSet_disjoint (disjoint_keys f hn)]
  exact congrArg (· + _) (inside_weight _ _)

end
end Dary.Root
