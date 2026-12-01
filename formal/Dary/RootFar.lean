import Dary.LeafInduction
import Dary.RootTransfer
import Dary.LeafIncrement
import Dary.Far

namespace Dary.Root.FarRoot
open Dary.Profile

theorem count_source {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k) (n : Nat) :
    sourceColumn d hd (evenTree d k hd hk) n = evenCount d hd k n := by
  cases n with
  | zero => simp [evenCount_past _ _ hk]
  | succ n => rw [sourceColumn_positive _ _ _ _ (by omega),copies_even_eq_evenCount]

theorem clone_prior {d k i : Nat} (hd : 2 ≤ d) (prior : EarlierColumns d hd k)
    (hi : 0<i) (hlt : i<k) (s : Nat) :
    (s+i)*evenCount d hd i s ≤ s*evenCount d hd i (s+1) := by
  simpa only [leaves_evenTree,count_source] using
    source_cloning_growth hd _ (prior i hi hlt) s

theorem delete_prior {d k i : Nat} (hd : 2 ≤ d) (prior : EarlierColumns d hd k)
    (hi : 0<i) (hlt : i<k) {x : Nat} (hx : 0<x) :
    (x-i)*evenCount d hd i x ≤ x*evenCount d hd i (x-1) := by
  have h := source_deletion_growth hd _ (by simpa only [leaves_evenTree] using hi)
    (prior i hi hlt) (x-1)
  simpa only [leaves_evenTree,count_source,show x-1+1=x by omega] using h

/-- A pointwise comparison for a positioned ordered pair of branch widths,
including zero old counts. -/
theorem pair_credit {d k p s x y h i : Nat} (hd : 2 ≤ d) (prior : EarlierColumns d hd k)
    (hs : 0<s) (hx : 0<x) (hy : (d-1)*s ≤ y) (hh : p ≤ h) (hi : i ≤ p+1)
    (hip : i ≤ x) (hpos : 0<h) (ipos : 0<i) (hlt : h<k) (ilt : i<k)
    (cut : (d-1)*(p+1)*(s+p)+x ≤ (d-1)*p*x) :
    (y+1)*(evenCount d hd h s*evenCount d hd i x) ≤
       y*(evenCount d hd h (s+1)*evenCount d hd i (x-1)) := by
  have hclone := clone_prior hd prior hpos hlt s
  have hdelete := delete_prior hd prior ipos ilt hx
  let t : Nat := d-1
  have ht : 0<t := by dsimp [t]; omega
  have hcr := Far.relative_at_far (t:ℚ) p s x y h i
    (by exact_mod_cast ht) (by positivity) (by exact_mod_cast hs) (by exact_mod_cast hx)
    (by exact_mod_cast hy) (by exact_mod_cast hh) (by exact_mod_cast hi)
    (by exact_mod_cast hip) (by exact_mod_cast cut)
  have hdel' : ((x:ℚ)-(i:ℚ))*(evenCount d hd i x:ℚ) ≤
      (x:ℚ)*(evenCount d hd i (x-1):ℚ) := by
    rw [←Nat.cast_sub hip]
    exact_mod_cast hdelete
  have hh' := Far.relative_factors (s:ℚ) x y h i (evenCount d hd h s) (evenCount d hd h (s+1))
    (evenCount d hd i x) (evenCount d hd i (x-1))
    (by exact_mod_cast hs) (by exact_mod_cast hx) (by positivity) (by positivity)
    (by exact_mod_cast hip) (show 0 ≤ (evenCount d hd h s:ℚ) by positivity)
    (show 0 ≤ (evenCount d hd i x:ℚ) by positivity) (by exact_mod_cast hclone) hdel' hcr
  exact_mod_cast hh'

theorem min_sum (s : Nat) (xs : List Nat) (h : ∀ t ∈ xs, s ≤ t) :
    xs.length*s ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

theorem contained_le {d k : Nat} (hd : 2 ≤ d) (hk : 0<k) (xs : List Nat) :
    (xs.map (evenCount d hd k)).sum ≤ evenCount d hd k xs.sum := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    exact (Nat.add_le_add_left ih _).trans (Carry.evenCount_superadd hd hk a l.sum)

/-- A branch below the smaller target width eliminates every crossing allocation. -/
theorem vacant_dominated {d k s : Nat} (hd : 2 ≤ d) (hk : 0<k) (rest : List Nat)
    (hs : s<k/d) :
    partitionScore d hd k (s::rest) ≤ evenCount d hd k (s::rest).sum := by
  have h0 := evenCount_past d hd hs
  have h1 : evenCount d hd (k/d+1) s = 0 := evenCount_past d hd (by omega)
  unfold partitionScore
  simp only [List.map_cons, h0, h1, marks_zero_front, Nat.add_zero]
  exact contained_le hd hk (s::rest)

/-- A relative credit on the full crossing coefficient suffices, including
degree zero where every target branch has the same width. -/
theorem relative_crossing_step {d k s x q : Nat} (hd : 2≤d) (hk : 2≤k)
    (mid : List Nat) (budget : q≤s+mid.sum) (gap : s+2≤x)
    (rel : let row:=Carry.columnState (evenCount d hd) (k/d)
      (q+1)*marks ((s::x::mid).map row) (k%d)≤q*marks (((s+1)::(x-1)::mid).map row) (k%d))
    (payment : ∀ a b, evenCount d hd k a + evenCount d hd k b +
      b*Carry.increment (evenCount d hd) k a ≤ evenCount d hd k (a+b)) :
    partitionScore d hd k (s::x::mid) ≤ evenCount d hd k (s::x::mid).sum ∨
    partitionScore d hd k (s::x::mid) ≤ partitionScore d hd k ((s+1)::(x-1)::mid) := by
  let C:=evenCount d hd
  have cost : ((s::x::mid).map (C k)).sum ≤
      (((s+1)::(x-1)::mid).map (C k)).sum+Carry.increment C k x := by
    have hmon := Carry.evenCount_mono_step hd s k
    have hxinc := Carry.telescoped_increment hd k (x-1)
    have hxmon := Carry.evenCount_increment_mono hd k (show x-1≤x by omega)
    rw [show x-1+1=x by omega] at hxinc
    dsimp only [C]; simp only [List.map_cons,List.sum_cons]; omega
  have pay : ((s::x::mid).map (C k)).sum + q*Carry.increment C k x ≤ C k (s::x::mid).sum := by
    have bound := contained_le hd (by omega : 0<k) (s::mid)
    have hpmt := payment x (s+mid.sum)
    have hq := Nat.mul_le_mul_right (Carry.increment C k x) budget
    have eq : (s::x::mid).sum = x+(s+mid.sum) := by simp; omega
    rw [eq]
    dsimp only [C] at *
    simp only [List.map_cons,List.sum_cons] at *
    omega
  exact (Far.transfer_or_domination _ _ _ _ _ _ _ rel cost pay).symm

/-- A relative crossing gain absorbs the possible loss of contained copies.
The credit parameter may be any lower bound on the total outside the large branch. -/
theorem relative_step {d k s x q : Nat} (hd : 2≤d) (hk : 2≤k)
    (mid : List Nat) (budget : q≤s+mid.sum) (gap : s+2≤x)
    (enough : ∀ {h i : Nat}, (h=k/d ∨ h=k/d+1) → (i=k/d ∨ i=k/d+1) →
      (q+1)*(evenCount d hd h s*evenCount d hd i x)≤
        q*(evenCount d hd h (s+1)*evenCount d hd i (x-1)))
    (payment : ∀ a b, evenCount d hd k a + evenCount d hd k b +
      b*Carry.increment (evenCount d hd) k a ≤ evenCount d hd k (a+b)) :
    partitionScore d hd k (s::x::mid) ≤ evenCount d hd k (s::x::mid).sum ∨
    partitionScore d hd k (s::x::mid) ≤ partitionScore d hd k ((s+1)::(x-1)::mid) := by
  let C:=evenCount d hd
  let row:=Carry.columnState C (k/d)
  have rel := Far.moving_pair (q+1) q (row s) (row x) (row (s+1)) (row (x-1))
    (enough (Or.inl rfl) (Or.inl rfl)) (enough (Or.inl rfl) (Or.inr rfl))
    (enough (Or.inr rfl) (Or.inl rfl)) (enough (Or.inr rfl) (Or.inr rfl))
    (mid.map row) (k%d)
  have swapRow (a b : Nat) :
      marks (mid.map row ++ [row a,row b]) (k%d) = marks ((a::b::mid).map row) (k%d) :=
    marks_perm (List.perm_append_comm (l₁ := mid.map row) (l₂ := [row a,row b])) _
  rw [swapRow,swapRow] at rel
  exact relative_crossing_step hd hk mid budget gap rel payment

/-- The far cutoff gives a root transfer or a direct upper bound.
Its sole same-width growth input is the explicit increment payment. -/
theorem far_or_domination {d k s x : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (prior : EarlierColumns d hd k) (hp : 0<k/d) (hlt : k/d+1<k)
    (mid : List Nat) (hl : mid.length+2=d) (hmin : ∀ i ∈ mid, s ≤ i)
    (hs : k/d ≤ s) (gap : s+2 ≤ x)
    (cut : (d-1)*(k/d+1)*(s+k/d)+x ≤ (d-1)*(k/d)*x)
    (payment : ∀ a b, evenCount d hd k a + evenCount d hd k b +
      b*Carry.increment (evenCount d hd) k a ≤ evenCount d hd k (a+b)) :
    partitionScore d hd k (s::x::mid) ≤ evenCount d hd k (s::x::mid).sum ∨
    partitionScore d hd k (s::x::mid) ≤ partitionScore d hd k ((s+1)::(x-1)::mid) := by
  let C := evenCount d hd
  let P := k/d
  let y := s+mid.sum
  let row := Carry.columnState C P
  have hs0 : 0<s := by omega
  have hx0 : 0<x := by omega
  have hminsum := min_sum s mid hmin
  have hy : (d-1)*s ≤ y := by
    have hlen : d-1=mid.length+1 := by omega
    rw [hlen,Nat.succ_mul]
    dsimp [y]; omega
  have enough {h i : Nat} (hw : h=P ∨ h=P+1) (iw : i=P ∨ i=P+1) :
      (y+1)*(C h s*C i x) ≤ y*(C h (s+1)*C i (x-1)) := by
    dsimp only [P] at hw iw
    apply pair_credit hd prior hs0 hx0 hy (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) cut
  exact relative_step hd hk mid le_rfl gap enough payment

/-- Far partitions at every target above the one-or-two block. -/
theorem far_step {d k s x : Nat} (hd : 3 ≤ d) (hk : 2 ≤ k)
    (prior : EarlierColumns d (by omega) k) (hp : 0<k/d) (hlt : k/d+1<k)
    (mid : List Nat) (hl : mid.length+2=d) (hmin : ∀ i ∈ mid, s ≤ i)
    (hs : k/d ≤ s) (gap : s+2 ≤ x)
    (cut : (d-1)*(k/d+1)*(s+k/d)+x ≤ (d-1)*(k/d)*x) :
    partitionScore d (by omega) k (s::x::mid) ≤ evenCount d (by omega) k (s::x::mid).sum ∨
    partitionScore d (by omega) k (s::x::mid) ≤ partitionScore d (by omega) k ((s+1)::(x-1)::mid) :=
  far_or_domination (by omega) hk prior hp hlt mid hl hmin hs gap cut (Carry.evenCount_payment hd hk)

end Dary.Root.FarRoot
