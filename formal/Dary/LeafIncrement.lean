import Dary.LeafAlignment
import Dary.RootStarAlgebra
import Dary.LeafPair
import Dary.Far

namespace Dary.Carry
open Profile

private theorem combined_mul {a b c d s t : Nat} (hs : a+b ≤ s) (hc : c ≤ t) (hd : d ≤ t) :
    a*c + b*d ≤ s*t := by
  calc
    _ ≤ a*t + b*t := Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hd)
    _ = (a+b)*t := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs

private theorem common_mul {a b c d s t : Nat} (ha : a ≤ s) (hb : b ≤ s) (ht : c+d ≤ t) :
    a*c + b*d ≤ s*t := by
  simpa only [Nat.mul_comm] using combined_mul ht ha hb

/-- A distinguished additive slot pays for both products. All other slots only
need to dominate their two original factors individually. -/
private theorem marks_add_head {a b z : Nat×Nat} {xs ys zs : List (Nat×Nat)}
    (h0 : a.1+b.1 ≤ z.1) (h1 : a.2+b.2 ≤ z.2)
    (hx : ∀ t, marks xs t ≤ marks zs t) (hy : ∀ t, marks ys t ≤ marks zs t) (t : Nat) :
    marks (a::xs) t + marks (b::ys) t ≤ marks (z::zs) t := by
  cases t with
  | zero => exact combined_mul h0 (hx _) (hy _)
  | succ t =>
    simp only [marks_cons_succ]
    have h0' := combined_mul h0 (hx (t+1)) (hy (t+1))
    have h1' := combined_mul h1 (hx t) (hy t)
    omega

/-- A distinguished common slot also works when the remaining product pays
for both original products. -/
private theorem marks_common_head {a b z : Nat×Nat} {xs ys zs : List (Nat×Nat)}
    (ha : a.1 ≤ z.1 ∧ a.2 ≤ z.2) (hb : b.1 ≤ z.1 ∧ b.2 ≤ z.2)
    (ht : ∀ t, marks xs t + marks ys t ≤ marks zs t) (t : Nat) :
    marks (a::xs) t + marks (b::ys) t ≤ marks (z::zs) t := by
  cases t with
  | zero => exact common_mul ha.1 hb.1 (ht _)
  | succ t =>
    simp only [marks_cons_succ]
    have h0 := common_mul ha.1 hb.1 (ht (t+1))
    have h1 := common_mul ha.2 hb.2 (ht t)
    omega

private theorem normal_marks (Q : Nat → Nat×Nat)
    (hQ : ∀ a b, (Q a).1+(Q b).1 ≤ (Q (a+b)).1 ∧ (Q a).2+(Q b).2 ≤ (Q (a+b)).2)
    (xs : List (Nat×Nat)) (hn : xs ≠ []) (t : Nat) :
    marks ((xs.map Prod.fst).map Q) t + marks ((xs.map Prod.snd).map Q) t ≤
      marks ((xs.map fun z => z.1+z.2).map Q) t := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    clear hn
    apply marks_add_head (hQ _ _).1 (hQ _ _).2
    all_goals
      intro j
      apply marks_monotone
      induction xs with
      | nil => exact .nil
      | cons y ys ih =>
        have hh := hQ y.1 y.2
        apply List.Forall₂.cons _ ih
        dsimp only
        constructor <;> omega

theorem aligned_marks (Q : Nat → Nat×Nat)
    (hQ : ∀ a b, (Q a).1+(Q b).1 ≤ (Q (a+b)).1 ∧ (Q a).2+(Q b).2 ≤ (Q (a+b)).2)
    (mono : ∀ a b, a ≤ b → (Q a).1 ≤ (Q b).1 ∧ (Q a).2 ≤ (Q b).2)
    {xs ys zs : List Nat} (h : SiblingAlignment xs ys zs) (t : Nat) :
    marks (xs.map Q) t + marks (ys.map Q) t ≤ marks (zs.map Q) t := by
  cases h with
  | add xs hn => exact normal_marks Q hQ xs hn t
  | carry x y z hx hy xs hn =>
    exact marks_common_head (mono _ _ hx) (mono _ _ hy) (normal_marks Q hQ xs hn) t

/-- Elementary symmetric coefficients of positive degree are superadditive on
coordinatewise sums and monotone on either input, even for an empty list. -/
private theorem elem_both (L : List (Nat×Nat)) (j : Nat) :
    (Root.Star.elem j (L.map Prod.fst) ≤ Root.Star.elem j (L.map fun u => u.1+u.2)) ∧
    (Root.Star.elem j (L.map Prod.snd) ≤ Root.Star.elem j (L.map fun u => u.1+u.2)) ∧
    (0 < j → Root.Star.elem j (L.map Prod.fst) + Root.Star.elem j (L.map Prod.snd) ≤
      Root.Star.elem j (L.map fun u => u.1+u.2)) := by
  induction L generalizing j with
  | nil => cases j <;> simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have p := ih (j+1)
      have q := ih j
      have summed := combined_mul (le_refl (x.1+x.2)) q.1 q.2.1
      simp only [List.map_cons,Root.Star.elem_cons]
      have h0 := p.2.2 (Nat.zero_lt_succ _)
      omega

theorem aligned_elem {xs ys zs : List Nat} (h : SiblingAlignment xs ys zs)
    (j : Nat) (hj : 2 ≤ j) :
    Root.Star.elem j xs + Root.Star.elem j ys ≤ Root.Star.elem j zs := by
  cases h with
  | add L _ => exact (elem_both L j).2.2 (by omega)
  | carry x y z hx hy L hn =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    simp only [Root.Star.elem_cons]
    have h0 := (elem_both L (i+1)).2.2 (by omega)
    have h1 := common_mul hx hy ((elem_both L i).2.2 (by omega))
    omega

theorem evenCount_pair {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    evenCount d hd 2 n = n.choose 2 := by
  cases n with
  | zero => rw [evenCount_past d hd (by decide : 0 < 2)]; rfl
  | succ n =>
    rw [← Root.copies_even_eq_evenCount hd (by decide : 0 < 2) (Nat.succ_pos n),
      evenTree_star hd (le_refl _) hd, copies_pair _ (arity_evenTree _ _ _ _), leaves_evenTree]

@[simp] theorem increment_two {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    increment (evenCount d hd) 2 n = n := by
  simp [increment,evenCount_pair hd,Nat.choose_succ_succ,Nat.choose_one_right]

private theorem aligned_increment_term {d k : Nat} (hd : 3 ≤ d) (hk : 3 ≤ k) (a b : Nat) :
    let C := evenCount d (show 2 ≤ d by omega)
    let p := k/d
    let term := fun n => marks ((increment C p (n/d),increment C (p+1) (n/d)) ::
      (siblings d n).map (columnState C p)) (k%d)
    term a + term b ≤ term (a+b) := by
  dsimp only
  let C := evenCount d (show 2 ≤ d by omega)
  let p := k/d
  obtain ⟨xs,ys,zs,ha,hb,hc,hal⟩ := align_siblings hd a b
  by_cases hkd : k < d
  · have hq := Nat.div_eq_of_lt hkd
    have hr := Nat.mod_eq_of_lt hkd
    have hterm (n : Nat) :
        marks ((increment C p (n/d),increment C (p+1) (n/d)) ::
          (siblings d n).map (columnState C p)) (k%d) = Root.Star.elem (k-1) (siblings d n) := by
      have hk1 : k = (k-1)+1 := by omega
      simp only [p,hq,Nat.zero_add,increment,C,evenCount_empty,evenCount_one,Nat.sub_self,
        Nat.add_sub_cancel_left,hr]
      rw [hk1,marks_cons_succ]
      simp [columnState,Root.Star.elem]
      congr 1
      apply congrArg (fun f : Nat → Nat×Nat => (siblings d n).map f)
      funext x
      simp [columnState]
    change _ + _ ≤ _
    rw [hterm a,hterm b,hterm (a+b),Root.Star.elem_perm _ ha,Root.Star.elem_perm _ hb,
      Root.Star.elem_perm _ hc]
    exact aligned_elem hal _ (by omega)
  · have hp : 0 < p := Nat.div_pos (by omega) (by omega)
    have hsum : ∀ t, marks ((siblings d a).map (columnState C p)) t +
        marks ((siblings d b).map (columnState C p)) t ≤
        marks ((siblings d (a+b)).map (columnState C p)) t := by
      intro t
      rw [marks_perm (ha.map _) t,marks_perm (hb.map _) t,marks_perm (hc.map _) t]
      exact aligned_marks (columnState C p)
        (fun u v => ⟨evenCount_superadd _ hp u v,evenCount_superadd _ (Nat.succ_pos _) u v⟩)
        (fun u v huv => ⟨evenCount_mono _ _ huv,evenCount_mono _ _ huv⟩) hal t
    apply marks_common_head _ _ hsum
    · have hw : a/d ≤ (a+b)/d := Nat.div_le_div_right (show a ≤ a+b by omega)
      exact ⟨evenCount_increment_mono _ _ hw,evenCount_increment_mono _ _ hw⟩
    · have hw : b/d ≤ (a+b)/d := Nat.div_le_div_right (show b ≤ a+b by omega)
      exact ⟨evenCount_increment_mono _ _ hw,evenCount_increment_mono _ _ hw⟩

/-- The forward increments of every target width at least two are
superadditive, including the residue where one high slot disappears. -/
theorem evenCount_increment_superadd {d k : Nat} (hd : 3 ≤ d) (hk : 2 ≤ k) (a b : Nat) :
    let C := evenCount d (show 2 ≤ d by omega)
    increment C k a + increment C k b ≤ increment C k (a+b) := by
  let hd2 : 2 ≤ d := by omega
  let C := evenCount d hd2
  change increment C k a + increment C k b ≤ increment C k (a+b)
  have hzero : increment C k 0 = 0 := by
    simp only [increment,C,Nat.zero_add,evenCount_past d hd2 (k:=k) (n:=0) (by omega),
      evenCount_past d hd2 (k:=k) (n:=1) (by omega),Nat.zero_sub]
  by_cases h2 : k=2
  · subst k
    simp [C]
  by_cases ha : a=0
  · subst a; simp [hzero]
  by_cases hb : b=0
  · subst b; simp [hzero]
  have hi := evenCount_increment_superadd hd hk (a/d) (b/d)
  have hle : a/d+b/d ≤ (a+b)/d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)
  have hm := evenCount_increment_mono hd2 k hle
  have ht := aligned_increment_term hd (show 3≤k by omega) a b
  dsimp only at hi ht
  rw [show C = evenCount d hd2 by rfl,evenCount_increment hd2 hk a,
    evenCount_increment hd2 hk b,evenCount_increment hd2 hk (a+b)]
  omega
termination_by a+b
decreasing_by
  exact Nat.add_lt_add (Nat.div_lt_self (by omega) (by omega))
    (Nat.div_lt_self (by omega) (by omega))

/-- Direct domination pays the old crossing term using the same-width
increment. This theorem has no smaller-column or host optimality premise. -/
theorem evenCount_payment {d k : Nat} (hd : 3 ≤ d) (hk : 2 ≤ k) (x y : Nat) :
    let C := evenCount d (show 2 ≤ d by omega)
    C k x + C k y + y * increment C k x ≤ C k (x+y) := by
  dsimp only
  apply Dary.Far.increment_payment
  · exact evenCount_past _ _ (by omega)
  · intro n
    exact (telescoped_increment _ _ _).symm
  · exact evenCount_increment_superadd hd hk

end Dary.Carry
