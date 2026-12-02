import Dary.CarryStarSlot

namespace Dary.Carry
open Dary.Profile

/-- The local curvature inequalities off a carry for every adjacent pair
of star patterns, including the full d-star endpoint. -/
theorem local_star_noncarry {d K : ℕ} (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (c a b q : ℕ) (hc : c<d) (hj : 2≤c) (he : d=a+b+2) (hK : c+1<K) :
    LocalRegular d hd c (d*q+(b+1)) := by
  let C := evenCount d hd
  let p := 0
  let J := c
  let m := d*q+(b+1)
  let width := fun i : Bool => if i then J+1 else J
  let digit := fun i : Bool => if i then c+1 else c
  let A := fun i : Bool => (C (width i) q : ℚ)
  let B := fun i : Bool => (countWindow d hd (width i) q).fwd
  let L := fun i : Bool => (d:ℚ)*A i+(b+1:ℕ)*B i
  let x := rationalState C p q
  let y := rationalState C p (q+1)
  let xs := List.replicate a x ++ List.replicate b y
  let S := signedMarks xs
  let Z := fun i : Bool => noncarryCross S (digit i) x y
  have we i : width i=d*p+digit i := by cases i <;> simp [width,digit,p,J]
  have lower (i : Bool) : 2≤width i := by cases i <;> dsimp [width,J] <;> omega
  have smaller (i : Bool) : width i<K := by cases i <;> dsimp [width,J] <;> omega
  have dig (i : Bool) : digit i≤d := by cases i <;> dsimp [digit] <;> omega
  have grows i := source_growth hd prior (show 0<width i by have := lower i; omega) (smaller i) q
  have xe : x=(1,(q:ℚ)) := by simp [x,rationalState,p,C]
  have ye : y=(1,(q:ℚ)+1) := by simp [y,rationalState,p,C]
  have nx : 0≤x.1 ∧ 0≤x.2 := ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have xy : x.1≤y.1 ∧ x.2≤y.2 := by rw [xe,ye]; simp
  have ny : 0≤y.1 ∧ 0≤y.2 := ⟨nx.1.trans xy.1,nx.2.trans xy.2⟩
  have static (t : ℚ×ℚ) (ht : t∈xs) : 0≤t.1 ∧ 0≤t.2 := by
    rcases List.mem_append.mp ht with h|h
    · exact (List.mem_replicate.mp h).2 ▸ nx
    · exact (List.mem_replicate.mp h).2 ▸ ny
  have zs : ∀ k, 0≤detCoeff k Z := by
    intro k
    convert noncarry_cross_det xs static (c:ℤ) x y k using 1
  have xn i : 0≤(Z i).prev := by
    have h := signedMarks_nonneg xs static
    have hn (r : ℤ) := h r
    dsimp [Z,noncarryCross,bilinear,S]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hn _) nx.1) nx.1)
      (mul_nonneg (hn _) (add_nonneg (mul_nonneg nx.1 nx.2) (mul_nonneg nx.2 nx.1))))
      (mul_nonneg (mul_nonneg (hn _) nx.2) nx.2)
  have bpos i : 0≤B i := sub_nonneg.mpr (grows i).mono_fwd
  have apos i : 0≤A i := Nat.cast_nonneg _
  have wl (i : Bool) : B i≤ L i := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℚ)≤(b+1:ℕ) by exact_mod_cast Nat.le_add_left 1 b) (bpos i)
    dsimp [L]; linarith only [h,mul_nonneg (show (0:ℚ)≤d by positivity) (apos i)]
  have swap (i t : Bool) : (L i-B i)*(Z t).next ≤ (L i+B i)*(Z t).now := by
    have G := (grows i).clone_fwd
    have bw : digit t≤width i+1 := by cases i <;> cases t <;> dsimp [digit,width,J] <;> omega
    have vw : 0<digit t := by cases t <;> dsimp [digit] <;> omega
    dsimp only [Z,S,xs]
    rw [xe,ye]
    apply star_slot_payment he (lower i) vw bw (A i) (B i) (apos i) (bpos i) G
    · intro h; dsimp [A,C]; rw [evenCount_past _ _ h,Nat.cast_zero]
    · intro h; dsimp [B,countWindow,Window.fwd]; rw [evenCount_past _ _ h,evenCount_past _ _ (by omega : q<width i)]; simp
  have eq (i : Bool) : rowWindow d hd J m i = noncarryWindow (L i) (B i) (Z i) := by
    have h := countWindow_noncarry hd p (digit i) a b q he (dig i) (by rw [←we]; exact lower i)
    rw [←we] at h
    simp only [List.map_append,List.map_replicate,sum_append_nat,sum_replicate_nat] at h
    dsimp only [rowWindow,m,width,J,noncarryWindow,Window.fwd,countWindow,
      rationalState,noncarryCross] at h ⊢
    dsimp [L,A,B,Z,S,xs,x,y,C,noncarryWindow,Window.fwd,countWindow,noncarryCross]
    have hde : (d:ℚ) = a+b+2 := by exact_mod_cast he
    convert h using 1 <;> congr 1 <;> dsimp [width,J,rationalState] <;>
      push_cast <;> rw [hde] <;> ring1
  apply noncarry_local_of_payment hd he (by omega : 1≤c) B bpos _ (fun _=>rfl)
  intro k
  rw [funext eq]
  exact noncarry_determinants L B Z wl bpos xn
    (fun i => bilinear_monotone S (signedMarks_nonneg xs static) _ nx nx ⟨le_rfl,le_rfl⟩ xy)
    (fun i => bilinear_monotone S (signedMarks_nonneg xs static) _ nx ny xy ⟨le_rfl,le_rfl⟩)
    zs swap k

end Dary.Carry
