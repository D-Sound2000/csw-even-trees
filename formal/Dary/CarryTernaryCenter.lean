import Dary.CarryTernaryAssembly

namespace Dary.Carry
open Dary.Profile

theorem scaled_one_slot (s f g : ℚ) (z : ℚ×ℚ) (hn : 0≤f) (hg : 0≤g)
    (hr : s*z.1≤f ∧ s*z.2≤g) (j : ℕ) :
    s*rationalMarks [z] j ≤ crossing 1 j f g := by
  rcases j with _|(_|j)
  · simpa [rationalMarks,crossing] using hr.1
  · simpa [rationalMarks,crossing] using hr.2
  · simp [rationalMarks,crossing,Nat.choose_eq_zero_of_lt (show 1<j+2 by omega)]

theorem ternary_amp {p K q : ℕ} (prior : Root.EarlierColumns 3 (by decide) K)
    (hp : 1≤p) (hK : p+1<K) (v : Degree → ℚ) (hv : ∀ k,0≤v k) {i : ℕ} :
    ternaryGain q * weightedQuad
        (rationalMarks ((staticCap 3 q).map (rationalState (evenCount 3 (by decide)) p))) i v ≤
      projectQuad 1 i (evenCount 3 (by decide) p q) (evenCount 3 (by decide) (p+1) q)
        (v .zero) (v .one) (v .two) := by
  let F := evenCount 3 (by decide)
  have hl := static_length (by decide : 2≤3) q
  cases hs : staticCap 3 q with
  | nil => rw [hs] at hl; contradiction
  | cons t xs =>
    have htl : xs=[] := by rw [hs] at hl; simpa using hl
    subst xs
    have ht : t∈staticCap 3 q := by simp [hs]
    let z:=rationalState F p t
    have room : ternaryGain q*z.1≤(F p q:ℚ) ∧ ternaryGain q*z.2≤(F (p+1) q:ℚ) :=
      ⟨ternary_room prior hp hK t ht _ (Or.inl rfl),ternary_room prior hp hK t ht _ (Or.inr rfl)⟩
    have H := weightedQuad_weights_mono (scaled_one_slot _ _ _ z (Nat.cast_nonneg _) (Nat.cast_nonneg _) room)
      i v hv
    rw [weightedQuad_scale,weightedQuad_project] at H
    exact H

theorem ternary_nonstar_center {K : ℕ} (prior : Root.EarlierColumns 3 (by decide) K)
    (p c n : ℕ) (hp : 1≤p) (hc : c<3)
    (hK : 3*p+c+1<K) (child : LocalRegular 3 (by decide) p (n+1))
    (old : LocalRegular 3 (by decide) (3*p+c) (n+1)) :
    LocalRegular 3 (by decide) (3*p+c) (3*(n+1)) := by
  let hd : 2≤3 := by decide
  let q := n+1
  let j := 3*p+c
  let F := evenCount 3 hd
  let width := fun i : Bool => if i then j+1 else j
  let digit := fun i : Bool => if i then c+1 else c
  let a := rowWindow 3 hd j q
  let f := countWindow 3 hd p q
  let g := countWindow 3 hd (p+1) q
  let xs := (staticCap 3 q).map (rationalState F p)
  have we i : width i=3*p+digit i := by cases i <;> simp [width,digit,j,Nat.add_assoc]
  have low i : 3≤width i := by rw [we]; omega
  have small i : width i<K := by cases i <;> dsimp [width,j] <;> omega
  have dig i : digit i≤3 := by cases i <;> dsimp [digit] <;> omega
  have hk : 0<j := by dsimp [j]; omega
  have eq (i : Bool) : rowWindow 3 hd j (3*q) i =
      carryWindow 3 (a i) (profWindow 3 (digit i) f g) := by
    have h := countWindow_carry hd p (digit i) n (dig i) (by rw [←we]; have := low i; omega)
    rw [←we] at h
    exact h
  have supp (i : Bool) (h : 0<(a i).now) :
      (width i:ℚ)≤q ∧ 0<f.now ∧ 0<g.now := by
    have hh : 0 < F (width i) q := by exact_mod_cast (show (0:ℚ)<F (width i) q from h)
    have wh := (evenCount_positive_iff hd _ _).1 hh
    have hdp : 3*p≤width i := by rw [we]; omega
    exact ⟨by exact_mod_cast wh,by
      change (0:ℚ)<F p q; exact_mod_cast (evenCount_positive_iff hd p q).2 (by omega),by
      change (0:ℚ)<F (p+1) q; exact_mod_cast (evenCount_positive_iff hd (p+1) q).2 (by omega)⟩
  have fact (i : Bool) : 6*(a i).now ≤ crossing 3 (digit i) f.now g.now := by
    have h := Root.Factorial.factorial_profile hd hp (dig i) q
    rw [←we] at h
    change (6:ℚ)*F (width i) q ≤ (3:ℕ).choose (digit i)*
      (F p q:ℚ)^(3-digit i)*(F (p+1) q:ℚ)^(digit i)
    exact_mod_cast h
  have emp (e : q=2) (i : Bool) : (a i).now=0 := by
    change (F (width i) q:ℚ)=0
    have h := low i
    exact_mod_cast evenCount_past 3 hd (by omega : q<width i)
  have kval : ∀ h,0≤childDet f g h := by rw [childDet_row]; exact child.1
  have wa (i : Bool) : 0≤(a i).second := countWindow_second_nonneg hd (width i) q
  have lowI (i : Bool) : ternaryGain q*(a i).second ≤
      projectQuad 1 (digit i) f.now g.now f.det (polarDet f g) g.det := by
    have h := child.2 _ (dig i)
    rw [←we,←childDet_row] at h
    have gain : 0≤ternaryGain q := by unfold ternaryGain; split <;> norm_num
    exact (mul_le_mul_of_nonneg_left h gain).trans (ternary_amp prior hp (by omega) _ kval)
  have det (k : Degree) := ternary_centered (c:=c) hp hc k digit width a f g
    dig (fun i l => by cases i <;> cases l <;> dsimp [digit] <;> omega)
    (fun i => by rw [we]; omega)
    (fun i l => by rw [we]; cases i <;> cases l <;> dsimp [digit] <;> omega)
    (fun i => source_growth hd prior (by have := low i; omega) (small i) q)
    (source_growth hd prior hp (by omega) q)
    (by simpa only [Nat.cast_succ] using source_growth hd prior (show 0<p+1 by omega) (by omega) q)
    kval wa supp fact emp lowI
  have an (i : Bool) : 0≤(a i).now := Nat.cast_nonneg _
  have gn (i : Bool) := source_growth hd prior (by have := low i; omega : 0<width i) (small i) q
  constructor
  · intro k
    change 0≤detCoeff k (rowWindow 3 hd j (3*q))
    rw [funext eq]
    exact le_trans (add_nonneg (pairs_nonneg k (fun i l =>
      mul_nonneg (sub_nonneg.mpr (gn i).mono_back) (sub_nonneg.mpr (gn l).mono_fwd)))
      (pairs_nonneg k (fun i l => mul_nonneg (an i) (wa l)))) (det k)
  · intro v hv
    have prev := local_old hd hk old hv
    have H := carry_host_propagation 1 v a (fun i=>carryWindow 3 (a i) (profWindow 3 (digit i) f g))
      _ an wa det prev
    change (countWindow 3 hd (3*j+v) (3*q)).second ≤
      weightedQuad (rationalMarks ((staticCap 3 (3*q)).map (rationalState F j))) v _
    rw [staticCap_digits (by decide : 0<3),List.map_replicate]
    simp only [rationalState]
    rw [show rationalMarks (List.replicate (3-2) ((F j q:ℚ),(F (j+1) q:ℚ))) =
      (fun r => crossing 1 r (F j q) (F (j+1) q)) from funext (fun r => rationalMarks_replicate _ _ _ _)]
    rw [countWindow_second_carry hd j v n hv (by omega)]
    rw [←funext eq] at H
    exact H

end Dary.Carry
