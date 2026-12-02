import Mathlib.Data.Finset.Card

/-! Elementary finite sums and products for distinguished child positions.
A box contains exactly the tuples whose coordinates belong to their indicated
finite sets. Counting disjoint boxes never counts multiple witnesses for an
assignment of equal shapes. -/

namespace Dary.Root
noncomputable section
open Classical

/-- Union a finite list of finite sets. -/
def unionOver {κ α : Type} (keys : List κ) (sets : κ → Finset α) : Finset α := by
  classical
  exact keys.foldr (fun k acc => sets k ∪ acc) ∅

@[simp] theorem mem_unionOver {κ α : Type} {keys : List κ} {sets : κ → Finset α} {x : α} :
    x ∈ unionOver keys sets ↔ ∃ k ∈ keys, x ∈ sets k := by
  classical
  induction keys with
  | nil => simp [unionOver]
  | cons k ks ih => simp [unionOver] at ih ⊢; aesop

/-- The cardinal of a disjoint union indexed by a duplicate-free list. -/
theorem card_unionOver {κ α : Type} (keys : List κ) (sets : κ → Finset α)
    (hn : keys.Nodup)
    (hd : ∀ a ∈ keys, ∀ b ∈ keys, a ≠ b → Disjoint (sets a) (sets b)) :
    (unionOver keys sets).card = (keys.map fun k => (sets k).card).sum := by
  classical
  induction keys with
  | nil => simp [unionOver]
  | cons k ks ih =>
    obtain ⟨hkn, hns⟩ := List.nodup_cons.mp hn
    have hdis : Disjoint (sets k) (unionOver ks sets) := by
      apply Finset.disjoint_left.mpr
      intro a ha hm
      obtain ⟨j, hj, hjm⟩ := mem_unionOver.mp hm
      exact Finset.disjoint_left.mp
        (hd k (by simp) j (by simp [hj]) (fun he => hkn (he ▸ hj))) ha hjm
    change (sets k ∪ unionOver ks sets).card = _
    rw [Finset.card_union_of_disjoint hdis, ih hns]
    · simp
    · intro a ha b hb
      exact hd a (by simp [ha]) b (by simp [hb])

/-- Cartesian product of two finite sets in the restricted mathlib cache. -/
def cart {α β : Type} (s : Finset α) (t : Finset β) : Finset (α × β) := by
  classical
  exact unionOver s.toList (fun a => t.image (Prod.mk a))

@[simp] theorem mem_cart {α β : Type} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ cart s t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  classical
  rcases p with ⟨a, b⟩
  simp [cart, Finset.mem_image]

theorem card_cart {α β : Type} (s : Finset α) (t : Finset β) :
    (cart s t).card = s.card * t.card := by
  classical
  unfold cart
  rw [card_unionOver _ _ s.nodup_toList]
  · have hx : ∀ a : α, (t.image (Prod.mk a)).card = t.card :=
      fun _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    simp only [hx]
    suffices ∀ (l : List α), (l.map (fun _ => t.card)).sum = l.length * t.card by
      simpa using this s.toList
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy
    exact hab (congrArg Prod.fst hz.symm)

def consTuple {n : Nat} {A : Fin (n+1) → Type}
    (p : A 0 × ((i : Fin n) → A i.succ)) (i : Fin (n+1)) : A i :=
  Fin.cases p.1 p.2 i

theorem consTuple_injective {n : Nat} {A : Fin (n+1) → Type} :
    Function.Injective (@consTuple n A) := by
  intro p q eq
  apply Prod.ext
  · exact congrFun eq 0
  · funext i
    simpa [consTuple] using congrFun eq i.succ

/-- All dependent tuples of choices in the given rows. -/
def box : (m : Nat) → {A : Fin m → Type} → ((i : Fin m) → Finset (A i)) →
    Finset ((i : Fin m) → A i)
  | 0, _, _ => {fun i => i.elim0}
  | n+1, _, rows => by
    classical
    exact (cart (rows 0) (box n (fun i => rows i.succ))).image consTuple

@[simp] theorem mem_box {m : Nat} {A : Fin m → Type} {rows : (i : Fin m) → Finset (A i)}
    {x : (i : Fin m) → A i} :
    x ∈ box m rows ↔ ∀ i, x i ∈ rows i := by
  classical
  induction m with
  | zero =>
    have hx : x = fun i => i.elim0 := funext fun i => i.elim0
    simp [box, hx]
  | succ n ih =>
    constructor
    · intro h i
      obtain ⟨⟨a, v⟩, hv, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hs⟩ := mem_cart.mp hv
      exact Fin.cases (by simpa [consTuple] using ha)
        (fun j => by simpa [consTuple] using ih.mp hs j) i
    · intro h
      refine Finset.mem_image.mpr ⟨⟨x 0, fun i => x i.succ⟩,
        mem_cart.mpr ⟨h 0, ih.mpr (fun i => h i.succ)⟩, ?_⟩
      funext i
      exact Fin.cases rfl (fun j => by simp [consTuple]) i

/-- Exact product over distinguished positions, with empty product one. -/
def prodSlots : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 1
  | n+1, f => f 0 * prodSlots n (fun i => f i.succ)

theorem prodSlots_mono {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    prodSlots m f ≤ prodSlots m g := by
  induction m with
  | zero => rfl
  | succ n ih => exact Nat.mul_le_mul (h 0) (ih (fun i => h i.succ))

theorem card_box (m : Nat) {A : Fin m → Type} (rows : (i : Fin m) → Finset (A i)) :
    (box m rows).card = prodSlots m (fun i => (rows i).card) := by
  classical
  induction m with
  | zero => simp [box, prodSlots]
  | succ n ih =>
    simp only [box, Finset.card_image_of_injective _ consTuple_injective,
      card_cart, ih, prodSlots]

theorem sum_map_mono {κ : Type} (l : List κ) {f g : κ → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    exact Nat.add_le_add (h _ (by simp)) (ih (fun i hi => h _ (by simp [hi])))

/-- The weighted score of distinct assignment rows. -/
def score {K : Type} (keys : Finset K) {m : Nat} (counts : K → Fin m → Nat) : Nat :=
  (keys.toList.map (fun k => prodSlots m (counts k))).sum

theorem score_mono {K : Type} (keys : Finset K) {m : Nat} {f g : K → Fin m → Nat}
    (h : ∀ k ∈ keys, ∀ i, f k i ≤ g k i) : score keys f ≤ score keys g :=
  sum_map_mono _ (fun k hk => prodSlots_mono (h k (Finset.mem_toList.mp hk)))

/-- Classify entire tuples by a finite collection of coordinatewise tests.
Pairwise disjointness is required only of different assignments. -/
theorem card_boxes {K : Type} {m : Nat} {A : Fin m → Type} (keys : Finset K)
    (rows : K → (i : Fin m) → Finset (A i))
    (hd : ∀ k ∈ keys, ∀ j ∈ keys, k ≠ j → Disjoint (box m (rows k)) (box m (rows j))) :
    (unionOver keys.toList (fun k => box m (rows k))).card =
      score keys (fun k i => (rows k i).card) := by
  rw [card_unionOver _ _ keys.nodup_toList]
  · simp only [card_box, score]
  · intro k hk j hj
    exact hd k (Finset.mem_toList.mp hk) j (Finset.mem_toList.mp hj)

end
end Dary.Root
