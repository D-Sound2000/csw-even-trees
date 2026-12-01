import Dary.CarryMarkedSlot

namespace Dary.Carry

theorem signedMarks_perm {xs ys : List (ℚ×ℚ)} (h : xs.Perm ys) (j : ℤ) :
    signedMarks xs j = signedMarks ys j := by
  induction h generalizing j with
  | nil => rfl
  | cons x _ ih => simp only [signedMarks,ih]
  | swap x y tail => simp only [signedMarks]; ring1
  | trans _ _ a b => exact (a j).trans (b j)

/-- A full nonstar partition, at any residue, satisfies the one-slot mixed
payment when supplied the lower-target cloning and child deletion estimates.
All other data are exact finite polynomial coefficients. -/
theorem nonstar_slot_payment {d a b c p u q : ℕ} (he : d = a+b+2)
    (hp : 1≤p) (hu : 1≤u) (hw : d*p+c≤u+1)
    (x y : ℚ×ℚ) (hx : 0≤x.1 ∧ 0≤x.2) (hy : x.1≤y.1 ∧ x.2≤y.2)
    (D₀ : ((q:ℚ)+1-p)*y.1 ≤ ((q:ℚ)+1)*x.1)
    (D₁ : ((q:ℚ)-p)*y.2 ≤ ((q:ℚ)+1)*x.2)
    (A B : ℚ) (hA : 0≤A) (hB : 0≤B) (hclone : (u:ℚ)*A≤q*B)
    (support : q<u → A=0) (past : q+1<u → B=0) :
    let xs := List.replicate a x ++ List.replicate b y
    let C := noncarryCross (signedMarks xs) c x y
    let L := (d:ℚ)*A+(b+1:ℕ)*B
    (L-B)*C.next ≤ (L+B)*C.now := by
  let xs := List.replicate a x ++ List.replicate b y
  let z := noncarryCross (signedMarks xs) c x y
  let L := (d:ℚ)*A+(b+1:ℕ)*B
  change (L-B)*z.next ≤ (L+B)*z.now
  let W := signedMarks (y::xs) (c:ℤ)
  let V := signedMarks (y::xs) ((c:ℤ)-1)
  have yn : 0≤y.1 ∧ 0≤y.2 := ⟨le_trans hx.1 hy.1,le_trans hx.2 hy.2⟩
  have xl (t : ℚ×ℚ) (ht : t ∈ List.replicate a x) : 0≤t.1 ∧ 0≤t.2 := by
    have h := List.mem_replicate.mp ht
    exact h.2 ▸ hx
  have pos (t : ℚ×ℚ) (ht : t∈y::xs) : 0≤t.1 ∧ 0≤t.2 := by
    rcases List.mem_cons.mp ht with rfl | h
    · exact yn
    · rcases List.mem_append.mp h with h|h
      · exact xl _ h
      · exact (List.mem_replicate.mp h).2 ▸ yn
  have w : 0≤W := signedMarks_nonneg _ pos _
  have v : 0≤V := signedMarks_nonneg _ pos _
  have eqn : z.next=y.1*W+y.2*V := by
    dsimp [z,noncarryCross,bilinear,W,V,signedMarks]
    rw [show (c:ℤ)-2=c-1-1 by omega]
    ring1
  have eqc : z.now=x.1*W+x.2*V := by
    dsimp [z,noncarryCross,bilinear,W,V,signedMarks]
    rw [show (c:ℤ)-2=c-1-1 by omega]
    ring1
  have zm : 0≤z.now := by rw [eqc]; exact add_nonneg (mul_nonneg hx.1 w) (mul_nonneg hx.2 v)
  have zn : 0≤z.next := by rw [eqn]; exact add_nonneg (mul_nonneg yn.1 w) (mul_nonneg yn.2 v)
  have Lpos : 0≤L := add_nonneg (mul_nonneg (by positivity) hA) (mul_nonneg (by positivity) hB)
  by_cases nz : z.next=0
  · rw [nz, mul_zero]
    exact mul_nonneg (add_nonneg Lpos hB) zm
  have zpos : 0<z.next := lt_of_le_of_ne zn (Ne.symm nz)
  let E : ℚ := p+y.2*V/z.next
  have Ebase : (p:ℚ)≤E := le_add_of_nonneg_right (div_nonneg (mul_nonneg yn.2 v) zn)
  have Emax : E ≤ p+1 := by
    apply add_le_add_left
    apply (div_le_iff₀ zpos).mpr
    rw [eqn]
    linarith only [mul_nonneg yn.1 w]
  have budget := high_slot_budget (b+1) y (List.replicate a x) yn xl (c:ℤ)
  have perm : (y::xs).Perm (List.replicate (b+1) y ++ List.replicate a x) := by
    rw [List.replicate_succ,List.cons_append]
    exact List.Perm.cons _ List.perm_append_comm
  have bv := signedMarks_perm perm ((c:ℤ)-1)
  have bz := signedMarks_perm (List.Perm.cons y perm) (c:ℤ)
  have marks : ((b:ℚ)+2)*(E-p)≤c := by
    dsimp only [E]
    rw [add_sub_cancel_left,←mul_div_assoc]
    apply (div_le_iff₀ zpos).mpr
    rw [eqn]
    dsimp [W,V]
    rw [←bv,←bz] at budget
    simp only [signedMarks,List.replicate_succ, List.cons_append,Nat.cast_succ,
      Int.cast_natCast] at budget
    simp only [signedMarks]
    linarith only [budget]
  have del : ((q:ℚ)+1-E)*z.next ≤ ((q:ℚ)+1)*z.now := by
    dsimp only [E]; rw [eqn,eqc]
    exact marginal_deletion D₀ D₁ w v (eqn ▸ zpos)
  have dd : 0≤(d:ℚ) := by positivity
  have en : 0≤E := le_trans (by positivity) Ebase
  have Hwidth : (d:ℚ)*p+c≤(u:ℚ)+1 := by exact_mod_cast hw
  have hD : (b:ℚ)+2 ≤ d := by exact_mod_cast (show b+2 ≤ d by omega)
  apply noncarry_cross_growth (by positivity : (0:ℚ)<q+1) (add_nonneg Lpos hB) zn del
  by_cases hqu : u≤q
  · have ww := noncarry_mark_geometry (q:=(q:ℚ)) (by exact_mod_cast hp) (show (2:ℚ)≤b+2 by linarith [show (0:ℚ)≤b by positivity])
      hD Ebase Emax marks Hwidth (by positivity) (by exact_mod_cast hqu)
    have bound := noncarry_clone_budget (r:=(b:ℚ)+1) dd (show (0:ℚ)<u by exact_mod_cast hu)
      hB en hclone (by convert ww using 1 <;> ring1)
    simpa only [L,Nat.cast_succ] using bound
  · have ha := support (by omega)
    by_cases eq : q+1=u
    · have bd := noncarry_mark_boundary (by positivity : (0:ℚ)≤p) hD marks Hwidth
        (by exact_mod_cast hu)
      have out := noncarry_edge_budget (E:=E) (q:=(q:ℚ)) (u:=(u:ℚ)) (r:=(b:ℚ)+1) (by exact_mod_cast eq) hB
        (by convert bd using 1 <;> ring1)
      simpa only [L,ha,mul_zero,zero_add,Nat.cast_succ] using out
    · rw [show L=0 by simp [L,ha,past (by omega)],past (by omega),mul_zero,mul_zero]

end Dary.Carry
