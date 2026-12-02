import Dary.CarryTP2Cross
import Dary.CarryTP2Loss

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial Dary.Root.Loss

theorem doubled_growth {d K i q : ℕ} (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (hi : 0<i) (small : i<K) (room : 2*i≤q+1) :
    evenCount d hd i (q+1)≤2*evenCount d hd i q := by
  have H := Root.FarRoot.delete_prior hd prior hi small (Nat.succ_pos q)
  simp only [Nat.add_one_sub_one] at H
  have t := Nat.mul_le_mul_right (evenCount d hd i q) (show q+1≤(q+1-i)*2 by omega)
  apply Nat.le_of_mul_le_mul_left (c:=q+1-i) _ (by omega)
  simpa only [←Nat.mul_assoc] using H.trans t

/-- The large full-root branch of total positivity. The lower column
supplies one quantitative growth gap at its (strictly smaller) quotient.
The four counting errors use the source-derived within/cross estimates. -/
theorem dense_full {d K : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (p b j n : ℕ) (hp : 1≤p) (hb : b<d) (je : d*p+b=j) (jk : j+1<K)
    (hn : j+1≤n) (quadratic : n<2*j*j) (dense : j≤n/d+1)
    (large : 11≤d ∨ 21≤j) (priorGap : SparseTP.predicate d p (n/d)) :
    SparseTP.predicate d j n := by
  let hd₂ : 2≤d := by omega
  let F:=evenCount d hd₂
  let D:=divisor d j
  let q:=n/d
  let x:=columnState F p q
  let y:=columnState F p (q+1)
  let rows:=fixedRows d hd₂ p n
  let X:=fun c=>crossCount d hd₂ p c n q
  let Y:=fun c=>crossCount d hd₂ p c n (q+1)
  let W:=fun c=>withinCount d hd₂ (d*p+c) n q
  let V:=fun c=>withinCount d hd₂ (d*p+c) n (q+1)
  have dₚ : d≤d*p := by simpa using Nat.mul_le_mul_left d hp
  have p₃ : 3*p≤d*p := Nat.mul_le_mul_right p hd
  have pd : p+2≤j := by omega
  have ep : d=3 → 2≤p := by intro e; subst d; omega
  have room : 2*p+1≤q := by
    by_cases t : d=3
    · have := ep t
      dsimp [q]; omega
    · have H:=Nat.mul_le_mul_right p (show 4≤d by omega)
      dsimp [q]; omega
  have hx : 0<x.1 ∧ 0<x.2 :=
    ⟨(evenCount_positive_iff hd₂ p q).2 (by omega),(evenCount_positive_iff hd₂ (p+1) q).2 (by omega)⟩
  have xy : x.1≤y.1 ∧ x.2≤y.2 := ⟨evenCount_mono_step hd₂ q p,evenCount_mono_step hd₂ q (p+1)⟩
  have lim : y.1≤2*x.1 ∧ y.2≤2*x.2 :=
    ⟨doubled_growth hd₂ prior hp (by omega) (by omega),doubled_growth hd₂ prior (Nat.succ_pos p) (by omega) (by omega)⟩
  have len : rows.length+1=d := by
    simp [rows,fixedRows,siblings_length d n (by omega : 0<d)]
    omega
  have mem (z) (hz : z∈rows) : z=x ∨ z=y := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp ht with h|h
    · exact Or.inl (by rw [(List.mem_replicate.mp h).2])
    · exact Or.inr (by rw [(List.mem_replicate.mp h).2])
  have fee : 1/(2:ℚ)^p ≤ gap F p q := by
    have h := (predicate_iff hd₂ p q (by omega)).mp priorGap
    have bound : ¬q<d*p-1 := by dsimp [q]; omega
    simpa only [if_neg bound] using h
  have hN := Nat.mod_add_div n d
  have cr := crossing_reserve x y rows b d p q n len hb (by omega)
    (by dsimp [q]; omega) hx xy mem lim fee
  dsimp only at cr
  simp only [coeff_nat] at cr
  have C0 (c : ℕ) (h : c≤d) : (0:ℚ)<X c ∧ (Y c:ℚ)/X c≤2 := cr.1 c h
  have threshold : 512*j^2*d*2^p≤D := by
    have h := SparseTP.full_width_threshold hd (by omega : d≤j) large
    have div := quotient_remainder d p b (by omega) hb
    rw [je] at div
    simpa only [div.1,divisor] using h
  have fees (c : ℕ) (hc : c≤d) (low : j≤d*p+c) :
      (D:ℚ)*W c≤(16*d)*X c ∧ (D:ℚ)*V c≤(16*d)*Y c := by
    have S := split_loss hd hp hc prior (by omega) ep n
    have small := divisor_mono d (by omega) low
    have h : D*W c≤(16*d)*X c := (Nat.mul_le_mul_right _ small).trans S.1
    have k : D*V c≤(16*d)*Y c := (Nat.mul_le_mul_right _ small).trans S.2
    exact ⟨by exact_mod_cast h,by exact_mod_cast k⟩
  have wb := fees b hb.le je.ge
  have wg := fees (b+1) (by omega) (by omega)
  have gapC : 1/(2*(2:ℚ)^p) ≤ (n:ℚ)*((Y (b+1):ℚ)/X (b+1)-(Y b:ℚ)/X b) := cr.2
  have result := perturbed_reserve threshold (by omega) (by omega) quadratic pd
    (C0 b hb.le).1 (C0 (b+1) (by omega)).1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    wb.1 wg.1 wb.2 wg.2 (C0 b hb.le).2 (C0 (b+1) (by omega)).2 gapC
  apply (predicate_iff hd₂ j n hn).mpr
  have shift : d*p+(b+1)=j+1 := by omega
  have H (c : ℕ) (hc : c≤d) : F (d*p+c) n=W c+X c ∧ F (d*p+c) (n+1)=V c+Y c :=
    two_root_scores hd₂ p c n hc (by omega)
  have h₁ := H b hb.le
  have h₂ := H (b+1) (by omega)
  rw [je] at h₁
  rw [shift] at h₂
  change _ ≤ gap F j n
  simp only [gap,rate,h₁.1,h₁.2,h₂.1,h₂.2,Nat.cast_add]
  apply le_trans _ result
  split
  · exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  · rfl

end Dary.Carry.TP
