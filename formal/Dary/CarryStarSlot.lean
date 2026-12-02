import Dary.CarryBase
import Dary.LeafStar

namespace Dary.Carry
open Dary.Profile Dary.Root Dary.Root.Star

theorem omit_max_bound (x k : ℕ) (mid : List ℕ) (hx : ∀ t∈mid,t≤x) :
    (x::mid).sum*elem k mid ≤ (k+1)*elem (k+1) (x::mid) := by
  rw [←euler,←firsts_deletions (x::mid)]
  conv_lhs => rw [←weighted_constant]
  rw [firsts_deletions]
  apply sum_map_mono
  intro z hz
  apply Nat.mul_le_mul_left
  rcases List.mem_cons.mp hz with h | h
  · subst z; rfl
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have perm := reinsert_perm ht
    exact (elem_perm k perm).trans_le (elem_front_mono (hx _ (perm.mem_iff.mpr (by simp))) k _)

theorem star_mark_pay {d h u v q A B O P : ℚ} (hd : h≤d) (hh : 0<h) (hu : 1≤u)
    (hv : v≤u+1) (hq : 0≤q) (hA : 0≤A) (hB : 0≤B) (hO : 0≤O)
    (hP : 0≤P) (cl : u*A≤q*B) (omitted : (d*q+h)*O ≤ v*P)
    (support : q<u → A=0) (edge : q<u → q+1=u ∨ B=0) :
    (d*A+h*B)*O ≤ 2*B*P := by
  have den : 0<d*q+h := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hq) hh
  have H : 0 < u := by linarith
  by_cases hqu : u≤q
  · have geom : v*(d*q+h*u)≤2*u*(d*q+h) := by
      have h₀ := mul_le_mul_of_nonneg_right hv (show 0≤d*q+h*u by
        exact add_nonneg (mul_nonneg (by linarith) hq) (mul_nonneg hh.le H.le))
      have h₁ := mul_nonneg (sub_nonneg.mpr hd) hq
      have h₂ := mul_nonneg hh.le (sub_nonneg.mpr hqu)
      have h₃ := mul_nonneg (show 0≤u-1 by linarith) (show 0≤d*q-h*u by linarith only [h₁,h₂])
      linarith only [h₀,h₃]
    have a := mul_le_mul_of_nonneg_left cl (show 0≤d*O by exact mul_nonneg (by linarith) hO)
    have b := mul_le_mul_of_nonneg_left geom hP
    have c := mul_le_mul_of_nonneg_left omitted (show 0≤d*q+h*u by
      exact add_nonneg (mul_nonneg (by linarith) hq) (mul_nonneg hh.le H.le))
    have D : O*(d*q+h*u)≤2*u*P := by
      apply le_of_mul_le_mul_left _ den
      linarith only [b,c]
    have E := mul_le_mul_of_nonneg_right D hB
    apply le_of_mul_le_mul_left _ H
    linarith only [a,E]
  · have qa : q<u := lt_of_not_ge hqu
    rw [support qa,mul_zero,zero_add]
    rcases edge qa with eq|zero
    · have G : h*v≤2*(d*q+h) := by
        have h₀ := mul_le_mul_of_nonneg_left hv hh.le
        have h₁ := mul_nonneg (sub_nonneg.mpr hd) hq
        have h₂ := mul_nonneg (show 0≤d by linarith) hq
        rw [←eq] at h₀
        linarith only [h₀,h₁,h₂]
      have a := mul_le_mul_of_nonneg_left omitted hh.le
      have b := mul_le_mul_of_nonneg_right G hP
      have pay : h*O≤2*P := by
        apply le_of_mul_le_mul_left _ den
        linarith only [a,b]
      linarith only [mul_le_mul_of_nonneg_left pay hB]
    · rw [zero]; simp

theorem bilateral_elementary (xs : List ℕ) (r s v : ℕ) :
    bilinear (signedMarks (xs.map fun n : ℕ => ((1:ℚ),(n:ℚ)))) v (1,r) (1,s) =
      (elem v (r::s::xs):ℚ) := by
  rw [bilinear_marks]
  have H := rationalMarks_nat ((r::s::xs).map (fun t=>((1:ℕ),t))) v
  simpa [elem,List.map_map,Function.comp_def] using H

theorem star_slot_payment {d a b u v q : ℕ} (he : d=a+b+2) (hu : 2≤u)
    (hv₁ : 0<v) (hv : v≤u+1)
    (A B : ℚ) (hA : 0≤A) (hB : 0≤B) (cl : (u:ℚ)*A≤q*B)
    (support : q<u → A=0) (past : q+1<u → B=0) :
    let x : ℚ×ℚ := (1,q)
    let y : ℚ×ℚ := (1,q+1)
    let xs := List.replicate a x ++ List.replicate b y
    let C := noncarryCross (signedMarks xs) v x y
    let L := (d:ℚ)*A+(b+1:ℕ)*B
    (L-B)*C.next ≤ (L+B)*C.now := by
  let S := List.replicate a q ++ List.replicate b (q+1)
  let mid := (q+1)::S
  have hm (t : ℕ) (ht : t∈mid) : t≤q+1 := by
    simp [mid,S,List.mem_replicate] at ht
    rcases ht with h|⟨_,h⟩|⟨_,h⟩ <;> omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv₁)
  let O := elem w mid
  let P := elem (w+1) ((q+1)::mid)
  have om := omit_max_bound (q+1) w mid hm
  have sm : ((q+1)::mid).sum = d*q+(b+2) := by
    simp [S,mid,sum_append_nat,sum_replicate_nat,he]
    ring1
  rw [sm] at om
  have diff : (elem (w+1) (q::mid):ℚ) = (P:ℚ)-O := by
    dsimp [P,O]
    simp only [elem_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring1
  have eidx : 0<((b:ℚ)+2) := by positivity
  have pay := star_mark_pay (d:=(d:ℚ)) (h:=(b:ℚ)+2) (u:=(u:ℚ)) (v:=(w+1:ℕ))
    (q:=(q:ℚ)) (O:=(O:ℚ)) (P:=(P:ℚ))
    (by exact_mod_cast (show b+2≤d by omega)) eidx (by exact_mod_cast (show 1≤u by omega))
    (by exact_mod_cast hv) (Nat.cast_nonneg _) hA hB (Nat.cast_nonneg _) (Nat.cast_nonneg _) cl
    (by exact_mod_cast om) (fun h=> support (by exact_mod_cast h))
    (fun h => by
      have hu' : q<u := by exact_mod_cast h
      by_cases edge : q+1=u
      · exact Or.inl (by exact_mod_cast edge)
      · exact Or.inr (past (by omega)))
  have L := bilateral_elementary S q (q+1) (w+1)
  have R := bilateral_elementary S (q+1) (q+1) (w+1)
  change _ = (P:ℚ) at R
  change _ = (elem (w+1) (q::mid):ℚ) at L
  rw [diff] at L
  dsimp only [noncarryCross]
  simp only [Nat.cast_succ]
  simp only [S,List.map_append,List.map_replicate,Nat.cast_succ] at L R
  rw [L,R]
  linarith only [pay]

end Dary.Carry
