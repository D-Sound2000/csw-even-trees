import Dary.RootFar
import Dary.RootBoxes
import Mathlib.Logic.Function.Basic

namespace Dary.Root.Dilation
noncomputable section
open Classical

/-- Choose one representative in each replacement tree at selected positions.
Outside the list a fixed representative is used so that no extra choices count. -/
def variants {α : Type} {β : α → Type} (rows : ∀ x, Finset (β x)) (base : ∀ x, β x) :
    List α → Finset ((x : α) → β x)
  | [] => {base}
  | x::xs => unionOver (rows x).toList (fun u =>
      (variants rows base xs).image (fun c => Function.update c x u))

theorem unchanged {α : Type} {β : α → Type} (rows : ∀ x, Finset (β x)) (base : ∀ x, β x)
    {xs : List α} {c : ∀ x, β x} (hc : c ∈ variants rows base xs) {y : α} (hy : y ∉ xs) :
    c y = base y := by
  induction xs generalizing c with
  | nil => simpa [variants] using congrFun (Finset.mem_singleton.mp hc) y
  | cons x xs ih =>
    obtain ⟨u,_,hu⟩ := mem_unionOver.mp hc
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    rw [Function.update_of_ne (by intro e; exact hy (by simp [e]))]
    exact ih hv (fun h => hy (by simp [h]))

theorem variants_card {α : Type} {β : α → Type} (rows : ∀ x, Finset (β x))
    (base : ∀ x, β x) (xs : List α) (hn : xs.Nodup) :
    (variants rows base xs).card = (xs.map fun x => (rows x).card).foldr (· * ·) 1 := by
  induction xs with
  | nil => simp [variants]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    let choices := variants rows base xs
    have same (u : β x) :
        (choices.image (fun c => Function.update c x u)).card = choices.card := by
      apply Finset.card_image_of_injOn
      intro f hf g hg he
      funext y
      by_cases e : y=x
      · subst y
        exact (unchanged rows base hf hx).trans (unchanged rows base hg hx).symm
      · simpa only [Function.update_of_ne e] using congrFun he y
    change (unionOver (rows x).toList (fun u => choices.image (fun c => Function.update c x u))).card = _
    rw [card_unionOver _ _ (rows x).nodup_toList]
    · simp only [same,mass_const_nat,Finset.length_toList,List.map_cons,List.foldr_cons]
      rw [show choices.card=_ from ih hn]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      rintro v h1 h2
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨g,_,he⟩ := Finset.mem_image.mp h2
      exact hab (by simpa using (congrFun he x).symm)

def project (t : Tree) (f : LeafPos t → Tree) (s : Selection (graft t f)) : Selection t :=
  s.image (fun z => (graftEquiv t f z).1)

theorem project_lift (t : Tree) (f : LeafPos t → Tree) (c : ∀ x, LeafPos (f x)) (s : Selection t) :
    project t f (s.map (graftLift t f c)) = s := by
  ext x
  simp [project,Finset.mem_image,Finset.mem_map,graftEquiv_lift]

private theorem agree_on {t : Tree} {f : LeafPos t → Tree} {c v : ∀ x, LeafPos (f x)}
    {s : Selection t} (he : s.map (graftLift t f c) = s.map (graftLift t f v))
    {x : LeafPos t} (hx : x ∈ s) : c x=v x := by
  have hm : graftLift t f c x ∈ s.map (graftLift t f c) := Finset.mem_map.mpr ⟨x,hx,rfl⟩
  rw [he] at hm
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hm
  have eq := congrArg (graftEquiv t f) hy
  simp only [graftEquiv_lift] at eq
  have head : y=x := congrArg Sigma.fst eq
  subst y
  exact (@sigma_mk_injective _ (fun q => LeafPos (f q)) x _ _ eq).symm

def lifts (t : Tree) (f : LeafPos t → Tree) (base : ∀ x, LeafPos (f x)) (s : Selection t) :
    Finset (Selection (graft t f)) :=
  (variants (fun x => positions (f x)) base s.toList).image (fun c => s.map (graftLift t f c))

theorem lifts_card (t : Tree) (f : LeafPos t → Tree) (base : ∀ x, LeafPos (f x)) (s : Selection t) :
    (lifts t f base s).card = (s.toList.map fun x => leaves (f x)).foldr (· * ·) 1 := by
  unfold lifts
  rw [Finset.card_image_of_injOn,variants_card _ _ _ s.nodup_toList]
  · simp only [positions_card]
  · intro a ha b hb he
    funext x
    by_cases h : x ∈ s
    · exact agree_on he h
    · have hm : x ∉ s.toList := by simpa using h
      exact (unchanged _ _ ha hm).trans (unchanged _ _ hb hm).symm

/-- Every successful subset independently chooses a representative in each of
its grafts. Distinct original subsets have disjoint families of lifts. -/
theorem graft_copies {p t : Tree} (f : LeafPos t → Tree) (base : ∀ x, LeafPos (f x))
    (weight : Nat) (lower : ∀ s ∈ copySets p t, weight ≤ (s.toList.map fun x => leaves (f x)).foldr (· * ·) 1) :
    weight*copies p t ≤ copies p (graft t f) := by
  let keys := (copySets p t).toList
  have hs : unionOver keys (lifts t f base) ⊆ copySets p (graft t f) := by
    intro v hv
    obtain ⟨s,hs,hv⟩ := mem_unionOver.mp hv
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
    rw [mem_copySets,restrict_graft_lift]
    exact (mem_copySets _ _ _).mp (Finset.mem_toList.mp hs)
  have card := Finset.card_le_card hs
  rw [card_unionOver _ _ (copySets p t).nodup_toList] at card
  · have minSum := mass_le_nat keys (fun _ => weight) (fun s => (lifts t f base s).card)
        (fun s hs => by change weight ≤ (lifts t f base s).card; rw [lifts_card]; exact lower s (Finset.mem_toList.mp hs))
    have h := minSum.trans card
    simpa only [keys,mass_const_nat,Finset.length_toList,card_copySets,Nat.mul_comm] using h
  · intro s _ u _ ne
    apply Finset.disjoint_left.mpr
    intro z hz hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hu
    exact ne (by simpa only [project_lift] using (congrArg (project t f) he).symm)

private theorem product_constant {α : Type} (xs : List α) (d : Nat) :
    (xs.map (fun _ => d)).foldr (·*·) 1 = d^xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.foldr_cons,List.length_cons,Nat.pow_succ,ih,Nat.mul_comm]

private theorem all_other {α : Type} [DecidableEq α] (xs : List α) (z : α)
    (r d : Nat) (hz : z ∉ xs) :
    xs.map (fun a => if a=z then r else d) = xs.map (fun _ => d) := by
  apply List.map_congr_left
  intro a ha
  simp [show a≠z by intro h; exact hz (h ▸ ha)]

private theorem exceptional_size {α : Type} [DecidableEq α] (xs : List α) (z : α)
    (r d : Nat) (hz : z ∈ xs) (hn : xs.Nodup) :
    (xs.map (fun a => if a=z then r else d)).sum = (xs.length-1)*d+r := by
  induction xs with
  | nil => simp at hz
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    by_cases e : a=z
    · subst a
      rw [List.map_cons,if_pos rfl,all_other l z r d ha,List.sum_cons,mass_const_nat]
      simp [Nat.add_comm]
    · have hmem : z ∈ l := (List.mem_cons.mp hz).resolve_left (Ne.symm e)
      have pos : 0<l.length := List.length_pos_of_mem hmem
      have hsplit : (l.length-1)*d+d=l.length*d := by
        rw [←Nat.succ_mul,show (l.length-1).succ=l.length by omega]
      simp only [List.map_cons,if_neg e,List.sum_cons,ih hmem hn,List.length_cons,Nat.add_one_sub_one]
      omega

private theorem exceptional_product {α : Type} [DecidableEq α] (xs : List α) (z : α)
    (r d : Nat) (hrd : r≤d) (hl : 0<xs.length) (hn : xs.Nodup) :
    r*d^(xs.length-1) ≤ (xs.map (fun a => if a=z then r else d)).foldr (·*·) 1 := by
  induction xs with
  | nil => simp at hl
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    by_cases e : a=z
    · subst a
      rw [List.map_cons,if_pos rfl,all_other l z r d ha]
      simp only [List.foldr_cons,product_constant,List.length_cons,Nat.add_one_sub_one,le_refl]
    · simp only [List.map_cons,if_neg e,List.foldr_cons,List.length_cons,Nat.add_one_sub_one]
      by_cases h : l.length=0
      · have he := List.eq_nil_of_length_eq_zero h
        subst l
        simpa using hrd
      · have prev := Nat.mul_le_mul_left d (ih (by omega) hn)
        have he : d^(l.length-1)*d=d^l.length := by
          rw [←Nat.pow_succ,show (l.length-1).succ=l.length by omega]
        calc
          _ = d*(r*d^(l.length-1)) := by rw [←he]; ring1
          _ ≤ _ := prev

private theorem inhabited_at {t : Tree} (h : 0 < leaves t) : Nonempty (LeafPos t) := by
  cases e : leafList t with
  | nil => have v := leafList_length t; rw [e] at v; simp at v; omega
  | cons a xs => exact ⟨a⟩

/-- Replacing all but one leaf by a d-star and the exceptional leaf by an
r-leaf branch gives at least r d^(k-1) distinct lifts of each old copy. -/
theorem dilation_partial {d k a r : Nat} (hd : 2≤d) (hk : 0<k) (ha : 0<a)
    (hr : 0<r) (hrd : r≤d) (ext : ColumnExtremality d hd (evenTree d k hd hk)) :
    r*d^(k-1)*Profile.evenCount d hd k a ≤ Profile.evenCount d hd k ((a-1)*d+r) := by
  let host := evenTree d a hd ha
  let target := evenTree d k hd hk
  have hostLeaves : leaves host=a := leaves_evenTree _ _ _ _
  have patLeaves : leaves target=k := leaves_evenTree _ _ _ _
  let z : LeafPos host := Classical.choice (inhabited_at (hostLeaves ▸ ha))
  let width (x : LeafPos host) := if x=z then r else d
  have pos (x) : 0<width x := by dsimp [width]; split <;> omega
  let f (x : LeafPos host) := evenTree d (width x) hd (pos x)
  have size (x) : leaves (f x)=width x := leaves_evenTree _ _ _ _
  let base (x : LeafPos host) := Classical.choice (inhabited_at (t:=f x) (size x ▸ pos x))
  have th : Arity d (graft host f) := arity_graft host (arity_evenTree _ _ _ _) f
    (fun _ => arity_evenTree _ _ _ _)
  have leavesG : leaves (graft host f) = (a-1)*d+r := by
    rw [leaves_graft]
    simpa only [size,width,leafList_length,hostLeaves] using
      exceptional_size (leafList host) z r d (mem_leafList _ _) (leafList_nodup _)
  have bound := graft_copies (p:=target) (t:=host) f base (r*d^(k-1)) (by
    intro s mem
    have sc : s.card=k := (matches_card ((mem_copySets _ _ _).mp mem)).trans patLeaves
    simpa only [size,width,Finset.length_toList,sc] using
      exceptional_product s.toList z r d hrd (by simpa only [Finset.length_toList,sc] using hk)
        s.nodup_toList)
  have hopt := ext _ th
  rw [leavesG,FarRoot.count_source] at hopt
  rw [show copies target host=Profile.evenCount d hd k a from copies_even_eq_evenCount hd hk ha] at bound
  exact bound.trans hopt

theorem dilation_full {d k a : Nat} (hd : 2≤d) (hk : 0<k) (ha : 0<a)
    (ext : ColumnExtremality d hd (evenTree d k hd hk)) :
    d^k*Profile.evenCount d hd k a ≤ Profile.evenCount d hd k (d*a) := by
  have h := dilation_partial hd hk ha (by omega : 0<d) (Nat.le_refl _) ext
  have width : d*d^(k-1)=d^k := by
    rw [Nat.mul_comm,←Nat.pow_succ,show (k-1).succ=k by omega]
  have total : (a-1)*d+d=d*a := by
    rw [←Nat.succ_mul,show (a-1).succ=a by omega,Nat.mul_comm]
  simpa only [width,total] using h

/-- For either balanced child of n, including the larger child at a nonzero
remainder, the full host has at least d^(k-1) times the child's count. -/
theorem child_growth {d k n a : Nat} (hd : 2≤d) (hk : 0<k)
    (ext : ColumnExtremality d hd (evenTree d k hd hk)) (ha : a ∈ Profile.capacities d n) :
    d^(k-1)*Profile.evenCount d hd k a ≤ Profile.evenCount d hd k n := by
  by_cases az : a=0
  · subst a; simp [Profile.evenCount_past d hd hk]
  simp only [Profile.capacities,List.mem_append,List.mem_replicate] at ha
  rcases ha with ⟨_,lo⟩ | ⟨r,hi⟩
  · subst a
    have h := dilation_full hd hk (Nat.pos_of_ne_zero az) ext
    have pow : d^(k-1) ≤ d^k := by
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hn : d*(n/d)≤n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n d
    exact (Nat.mul_le_mul_right _ pow).trans (h.trans (Carry.evenCount_mono hd _ hn))
  · subst a
    have hr : 0<n%d := by omega
    have h := dilation_partial hd hk (Nat.zero_lt_succ (n/d)) hr (Nat.mod_lt _ (by omega : 0<d)).le ext
    have idn : n/d*d+n%d=n := by rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
    simp only [Nat.add_one_sub_one,idn] at h
    have w : d^(k-1)≤n%d*d^(k-1) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d^(k-1)) hr
    exact (Nat.mul_le_mul_right _ w).trans h

end
end Dary.Root.Dilation
