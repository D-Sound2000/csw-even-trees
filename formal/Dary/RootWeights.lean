import Dary.RootSource
import Dary.LeafSize
import Dary.TreeEven

namespace Dary.Root
noncomputable section
open Classical

theorem natSum_perm {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def sumSet {α : Type} (s : Finset α) (f : α → Nat) : Nat := (s.toList.map f).sum

theorem sumSet_toFinset {α : Type} (l : List α) (hn : l.Nodup) (f : α → Nat) :
    sumSet l.toFinset f = (l.map f).sum := by
  exact natSum_perm ((List.toFinset_toList hn).map f)

theorem sumSet_image {α β : Type} (s : Finset α) (f : α → β) (hf : Function.Injective f)
    (g : β → Nat) : sumSet (s.image f) g = sumSet s (fun x => g (f x)) := by
  classical
  have he : (s.image f).toList.Perm (s.toList.map f) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (s.nodup_toList.map hf)).mpr
    intro a
    simp [Finset.mem_image]
  simpa [sumSet, List.map_map, Function.comp_def] using natSum_perm (he.map g)

theorem sumSet_disjoint {α : Type} {s t : Finset α} (hd : Disjoint s t) (f : α → Nat) :
    sumSet (s ∪ t) f = sumSet s f + sumSet t f := by
  classical
  have hh : s.toList.Disjoint t.toList := List.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)
  have he : (s ∪ t).toList.Perm (s.toList ++ t.toList) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.mpr
      ⟨s.nodup_toList, t.nodup_toList, hh⟩)).mpr
    intro a; simp
  simp only [sumSet, natSum_perm (he.map f), List.map_append, natSum_append]

@[simp] theorem sumSet_empty {α : Type} (f : α → Nat) : sumSet ∅ f = 0 := by simp [sumSet]

theorem sumSet_congr {α : Type} (s : Finset α) {f g : α → Nat} (h : ∀ i ∈ s, f i = g i) :
    sumSet s f = sumSet s g := by
  unfold sumSet
  exact congrArg List.sum (List.map_congr_left (fun i hi => h i (Finset.mem_toList.mp hi)))

theorem mul_sumSet {α : Type} (s : Finset α) (n : Nat) (f : α → Nat) :
    n * sumSet s f = sumSet s (fun i => n * f i) := by
  unfold sumSet
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [Nat.mul_add, ih]

/-- Every finite permutation of a list has a matching bijection of its actual
positions, even when some of the list entries coincide. -/
def ConsEquiv {m n : Nat} (e : Fin m ≃ Fin n) : Fin (m+1) ≃ Fin (n+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv i := Fin.cases rfl (fun j => by simp) i
  right_inv i := Fin.cases rfl (fun j => by simp) i

theorem reindex_of_perm {α : Type} {xs ys : List α} (hp : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ j, xs.get j = ys.get (e j) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun j => j.elim0⟩
  | cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨ConsEquiv e, fun i => Fin.cases rfl (fun j => by simpa [ConsEquiv] using he j) i⟩
  | swap a b l =>
    let e : Fin (l.length+2) ≃ Fin (l.length+2) := Equiv.swap 0 (Fin.succ 0)
    refine ⟨e, fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i⟩
    · simp [e]
    · simp [e]
    · have h0 : k.succ.succ ≠ 0 := by intro h; exact Nat.noConfusion (congrArg Fin.val h)
      have h1 : k.succ.succ ≠ (1 : Fin (l.length+2)) := by
        intro h
        have hv := congrArg Fin.val h
        change (k.val+1)+1 = 1 at hv
        omega
      simp [e, Equiv.swap_apply_def, h0, h1]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e, he⟩ := ih1
    obtain ⟨u, hu⟩ := ih2
    exact ⟨e.trans u, fun i => (he i).trans (hu (e i))⟩

theorem ofFn_perm_of_reindex {α : Type} {m n : Nat} {f : Fin m → α} {g : Fin n → α}
    (e : Fin m ≃ Fin n) (h : ∀ i, f i = g (e i)) : (List.ofFn f).Perm (List.ofFn g) := by
  have hn : (List.ofFn e).Nodup := by
    simpa only [map_ofFn_eq, id_eq] using (nodup_finIndices m).map e.injective
  have he : (List.ofFn e).Perm (List.ofFn (id : Fin n → Fin n)) := by
    apply (List.perm_ext_iff_of_nodup hn (nodup_finIndices n)).mpr
    intro i
    simp [List.mem_ofFn, e.surjective i]
  have hf : f = (fun i => g (e i)) := funext h
  simpa only [hf, map_ofFn_eq, id_eq] using he.map g

def finEqv {n m : Nat} (h : n = m) : Fin n ≃ Fin m where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem reindex_of_ofFn_perm {α : Type} {m n : Nat} {f : Fin m → α} {g : Fin n → α}
    (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ e : Fin m ≃ Fin n, ∀ i, f i = g (e i) := by
  obtain ⟨e,he⟩ := reindex_of_perm h
  let em : Fin m ≃ Fin (List.ofFn f).length := finEqv (List.length_ofFn.symm)
  let en : Fin (List.ofFn g).length ≃ Fin n := finEqv List.length_ofFn
  refine ⟨(em.trans e).trans en, fun i => ?_⟩
  simpa [em, en, finEqv, List.get_eq_getElem] using he (em i)

theorem node_shape_iff_perm {m n : Nat} {f : Fin m → Tree} {g : Fin n → Tree} :
    SameShape (.node m f) (.node n g) ↔
    (List.ofFn (fun i => shape (f i))).Perm (List.ofFn (fun i => shape (g i))) := by
  constructor
  · intro hh
    obtain ⟨e,h⟩ := sameShape_node_iff.mp hh
    exact ofFn_perm_of_reindex e (fun i => shape_eq_shape.mpr (h i))
  · intro h
    obtain ⟨e,he⟩ := reindex_of_ofFn_perm h
    exact .node e (fun i => shape_eq_shape.mp (he i))

end
end Dary.Root
