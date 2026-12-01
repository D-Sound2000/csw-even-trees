import Dary.LeafSingle

namespace Dary

/-- Replace each host leaf by its own rooted tree. -/
def graft : (t : Tree) → (LeafPos t → Tree) → Tree
  | .leaf, f => f PUnit.unit
  | .node m ch, f => .node m (fun i => graft (ch i) (fun y => f ⟨i,y⟩))

theorem arity_graft {d : Nat} (t : Tree) (ht : Arity d t) (f : LeafPos t → Tree)
    (hf : ∀ x, Arity d (f x)) : Arity d (graft t f) := by
  induction t with
  | leaf => exact hf PUnit.unit
  | node m ch ih => exact ⟨ht.1, ht.2.1, fun i => ih i (ht.2.2 i) _ (fun y => hf ⟨i,y⟩)⟩

theorem sum_flatten_nat (xs : List (List Nat)) : xs.flatten.sum = (xs.map List.sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [natSum_append, ih]

theorem leaves_graft (t : Tree) (f : LeafPos t → Tree) :
    leaves (graft t f) = ((leafList t).map fun x => leaves (f x)).sum := by
  induction t with
  | leaf => simp [leafList, graft]
  | node m ch ih =>
    simp [graft, leaves, leafList, List.map_flatten, sum_flatten_nat, map_ofFn_eq, ih,
      Function.comp_def]

/-- A graft leaf is an original position together with a position in its replacement tree. -/
def graftEquiv : (t : Tree) → (f : LeafPos t → Tree) →
    LeafPos (graft t f) ≃ ((x : LeafPos t) × LeafPos (f x))
  | .leaf, f => {
      toFun := fun y => ⟨PUnit.unit, y⟩
      invFun := fun ⟨x,y⟩ => by cases x; exact y
      left_inv := fun _ => rfl
      right_inv := fun ⟨x,_⟩ => by cases x; rfl }
  | .node m ch, f =>
    { toFun := fun ⟨i,p⟩ =>
        let y := graftEquiv (ch i) (fun a => f ⟨i,a⟩) p
        ⟨⟨i,y.1⟩,y.2⟩
      invFun := fun ⟨⟨i,p⟩,y⟩ =>
        ⟨i, (graftEquiv (ch i) (fun a => f ⟨i,a⟩)).symm ⟨p,y⟩⟩
      left_inv := fun ⟨i,p⟩ => by simp
      right_inv := fun ⟨⟨i,p⟩,y⟩ =>
        congrArg (fun z : ((a : LeafPos (ch i)) × LeafPos (f ⟨i,a⟩)) =>
          (⟨⟨i,z.1⟩,z.2⟩ : (x : LeafPos (.node m ch)) × LeafPos (f x)))
          ((graftEquiv (ch i) (fun a => f ⟨i,a⟩)).apply_symm_apply ⟨p,y⟩) }

/-- Select exactly one representative of each original leaf in its grafted tree. -/
def graftLift (t : Tree) (f : LeafPos t → Tree) (c : ∀ x, LeafPos (f x)) :
    LeafPos t ↪ LeafPos (graft t f) where
  toFun := fun x => (graftEquiv t f).symm ⟨x,c x⟩
  inj' := by intro x y h; exact congrArg Sigma.fst ((graftEquiv t f).symm.injective h)

@[simp] theorem graftEquiv_lift (t : Tree) (f : LeafPos t → Tree) (c : ∀ x, LeafPos (f x))
    (x : LeafPos t) : graftEquiv t f (graftLift t f c x) = ⟨x,c x⟩ :=
  Equiv.apply_symm_apply _ _

theorem graftLift_node {m : Nat} (ch : Fin m → Tree) (f : LeafPos (.node m ch) → Tree)
    (c : ∀ x, LeafPos (f x)) (i : Fin m) (x : LeafPos (ch i)) :
    graftLift (.node m ch) f c ⟨i,x⟩ = ⟨i, graftLift (ch i) (fun y => f ⟨i,y⟩)
      (fun y => c ⟨i,y⟩) x⟩ := rfl

theorem sectionAt_map_graft {m : Nat} (ch : Fin m → Tree) (f : LeafPos (.node m ch) → Tree)
    (c : ∀ x, LeafPos (f x)) (s : Selection (.node m ch)) (i : Fin m) :
    sectionAt (ch := fun j => graft (ch j) (fun a => f ⟨j,a⟩)) (s.map (graftLift _ f c)) i =
      (sectionAt s i).map (graftLift (ch i) (fun y => f ⟨i,y⟩) (fun y => c ⟨i,y⟩)) := by
  classical
  ext z
  rw [mem_sectionAt, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨j,y⟩,hy,he⟩
    change @Sigma.mk _ (fun a => LeafPos (graft (ch a) (fun y => f ⟨a,y⟩))) j (graftLift (ch j) (fun a => f ⟨j,a⟩) (fun a => c ⟨j,a⟩) y) = Sigma.mk i z at he
    cases he
    exact ⟨y,mem_sectionAt.mpr hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨i,y⟩,mem_sectionAt.mp hy,rfl⟩

/-- A subset using one representative at each selected original leaf induces
exactly its original tree, even when a graft has further internal vertices. -/
theorem restrict_graft_lift (t : Tree) (f : LeafPos t → Tree) (c : ∀ x, LeafPos (f x))
    (s : Selection t) : restrict (graft t f) (s.map (graftLift t f c)) = restrict t s := by
  classical
  induction t with
  | leaf =>
    by_cases h : PUnit.unit ∈ s
    · have he : s = {PUnit.unit} := by ext x; cases x; simp [h]
      subst s; simp
    · have he : s = ∅ := by ext x; cases x; simp [h]
      subst s; simp
  | node m ch ih =>
    change restrict (.node m _) _ = _
    rw [restrict_node, restrict_node]
    congr 1
    funext i
    rw [sectionAt_map_graft, ih]

end Dary
