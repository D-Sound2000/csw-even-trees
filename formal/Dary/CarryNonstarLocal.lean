import Dary.CarryData

namespace Dary.Carry
open Dary.Profile

theorem bilinear_monotone (s : ℤ → ℚ) (hs : ∀ j,0≤s j) (j : ℤ)
    {x y x' y' : ℚ×ℚ} (hx : 0≤x.1 ∧ 0≤x.2) (hy : 0≤y.1 ∧ 0≤y.2)
    (ax : x.1≤x'.1 ∧ x.2≤x'.2) (ay : y.1≤y'.1 ∧ y.2≤y'.2) :
    bilinear s j x y ≤ bilinear s j x' y' := by
  have t (i j u v : ℚ) (hp : 0≤i) (hq : 0≤j) (hu : i≤u) (hv : j≤v) :
      i*j ≤ u*v := mul_le_mul hu hv hq (hp.trans hu)
  unfold bilinear
  rw [mul_assoc,mul_assoc,mul_assoc (s _),mul_assoc (s _)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (t _ _ _ _ hx.1 hy.1 ax.1 ay.1) (hs _))
    (mul_le_mul_of_nonneg_left (add_le_add (t _ _ _ _ hx.1 hy.2 ax.1 ay.2)
      (t _ _ _ _ hx.2 hy.1 ax.2 ay.1)) (hs _)))
    (mul_le_mul_of_nonneg_left (t _ _ _ _ hx.2 hy.2 ax.2 ay.2) (hs _))

theorem noncarry_local_of_payment {d j a b q : ℕ} (hd : 2≤d) (he : d=a+b+2)
    (hj : 1≤j) (diff : Bool → ℚ)
    (hm : ∀ i, 0≤diff i)
    (hdet : ∀ k, conv k diff diff ≤ detCoeff k (rowWindow d hd j (d*q+(b+1))))
    (hf : ∀ i, diff i=(rowWindow d hd j q i).fwd) :
    LocalRegular d hd j (d*q+(b+1)) := by
  constructor
  · intro k
    exact le_trans (pairs_nonneg k (fun i l => mul_nonneg (hm i) (hm l))) (hdet k)
  · intro c hc
    have hprod := Nat.mul_le_mul_left d hj
    have hw : 2≤d*j+c := by omega
    rw [countWindow_second_noncarry hd j c a b q he hc hw]
    subst d
    rw [staticCap_residue]
    apply weightedQuad_mono
    · intro r
      apply rationalMarks_nonneg
      intro t ht
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
    · intro k
      convert hdet k using 1
      rw [funext hf]
      rfl

/-- Source-level predecessor extremality alone suffices for both local
inequalities off a carry in every nonstar mixed column dp+b, p≥1. -/
theorem local_nonstar_noncarry {d K : ℕ} (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (p c a b q : ℕ) (hp : 1≤p) (hc : c<d) (he : d=a+b+2) (hK : d*p+c+1<K) :
    LocalRegular d hd (d*p+c) (d*q+(b+1)) := by
  let C := evenCount d hd
  let J := d*p+c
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
  have dp : d≤d*p := by simpa using Nat.mul_le_mul_left d hp
  have pd : p*2 ≤ d*p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hd
  have we (i : Bool) : width i=d*p+digit i := by cases i <;> simp [width,digit,J,Nat.add_assoc]
  have lower (i : Bool) : 2≤width i := by rw [we]; omega
  have smaller (i : Bool) : width i<K := by cases i <;> dsimp [width,J] <;> omega
  have dig (i : Bool) : digit i≤d := by cases i <;> dsimp [digit] <;> omega
  have grows i := source_growth hd prior (show 0<width i by have := lower i; omega) (smaller i) q
  have gx := source_growth hd prior (show 0<p by omega) (show p<K by omega) q
  have gy := source_growth hd prior (show 0<p+1 by omega) (show p+1<K by omega) q
  have nx : 0≤x.1 ∧ 0≤x.2 := ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have xy : x.1≤y.1 ∧ x.2≤y.2 := ⟨gx.mono_fwd,gy.mono_fwd⟩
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
    have bw : d*p+digit t≤width i+1 := by
      rw [we]; cases i <;> cases t <;> dsimp [digit] <;> omega
    have del₁ : ((q:ℚ)-p)*y.2 ≤ ((q:ℚ)+1)*x.2 := by
      have h := gy.delete_fwd_center
      dsimp [Window.fwd,countWindow,rationalState,x,y,C] at h ⊢
      push_cast at h
      linarith only [h]
    have del₀ : ((q:ℚ)+1-p)*y.1 ≤ ((q:ℚ)+1)*x.1 := by
      have h := gx.delete_fwd_center
      dsimp [Window.fwd,countWindow,rationalState,x,y,C] at h ⊢
      linarith only [h]
    apply nonstar_slot_payment he hp (by have := lower i; omega) bw x y nx xy del₀ del₁
      (A i) (B i) (apos i) (bpos i) G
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
  apply noncarry_local_of_payment hd he (by omega) B bpos _ (fun _=>rfl)
  intro k
  rw [funext eq]
  exact noncarry_determinants L B Z wl bpos xn
    (fun i => bilinear_monotone S (signedMarks_nonneg xs static) _ nx nx ⟨le_rfl,le_rfl⟩ xy)
    (fun i => bilinear_monotone S (signedMarks_nonneg xs static) _ nx ny xy ⟨le_rfl,le_rfl⟩)
    zs swap k

end Dary.Carry
