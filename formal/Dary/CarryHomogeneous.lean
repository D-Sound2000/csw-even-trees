import Dary.CarryHomogeneousPay

namespace Dary.Carry.Dense
open Profile Root

private theorem zero_marks_cast (F : ℕ→ℕ→ℕ) (p : ℕ) (mid : List ℕ) :
    (marks (mid.map (columnState F p)) 0:ℚ) = product (fun i=>(F p i:ℚ)) mid := by
  induction mid with
  | nil => rfl
  | cons a xs ih =>
    change ((F p a*marks (xs.map (columnState F p)) 0:ℕ):ℚ)=(F p a:ℚ)*product (fun i=>(F p i:ℚ)) xs
    rw [Nat.cast_mul,ih]

theorem pure_transfer {d p s y : ℕ} (hd : 3≤d) (hp : 2≤p) (prior : EarlierColumns d (by omega) (d*p))
    (ps : p≤s) (sy : s≤y) (mid : List ℕ) (len : mid.length+2=d) (lo : ∀i∈mid,s≤i)
    (notFar : (d-1)*p*(y+1)<(d-1)*p*(s+p)+(y+1)) :
    partitionScore d (by omega) (d*p) (s::(y+1)::mid)≤partitionScore d (by omega) (d*p) ((s+1)::y::mid) := by
  let hd2 : 2≤d := by omega
  let F:=evenCount d hd2
  let f:=fun t=>(F p t:ℚ)
  let P:=product f mid
  have p3:=Nat.mul_le_mul_right p hd
  have pk : p+1<d*p := by omega
  have paid : (increment F (d*p) y:ℚ)-(increment F (d*p) s:ℚ)≤P*(f (s+1)*f y-f s*f (y+1)) := by
    by_cases full : d*p≤y+1
    · exact pure_local_pay hd hp prior ps sy mid len lo (fun t _ ty=>pure_room hd hp full notFar (by omega))
    · have no (t : ℕ) (h : t≤y) : increment F (d*p) t=0 := by
        rw [increment,show F (d*p) (t+1)=0 from evenCount_past _ _ (by omega),Nat.zero_sub]
      rw [no _ le_rfl,no _ sy,Nat.cast_zero,sub_self]
      have e:=(scalar_exchanges hd prior (show 0<p by omega) pk sy).1
      apply mul_nonneg (product_nonneg _ (fun _=>Nat.cast_nonneg _) mid) (sub_nonneg.mpr _)
      dsimp only [f,F]
      exact_mod_cast e
  let M:=marks (mid.map (columnState F p)) 0
  have prodEq : (M:ℚ)=P := zero_marks_cast F p mid
  rw [←prodEq] at paid
  have mov : increment F (d*p) y + F p s*(F p (y+1)*M) ≤
      increment F (d*p) s + F p (s+1)*(F p y*M) := by
    dsimp only [f] at paid
    exact_mod_cast (show (increment F (d*p) y:ℚ)+(F p s:ℚ)*(F p (y+1)*(M:ℚ))≤
      (increment F (d*p) s:ℚ)+(F p (s+1):ℚ)*(F p y*(M:ℚ)) by linarith only [paid])
  unfold partitionScore
  obtain ⟨hq,hr⟩:=quotient_remainder d p 0 (by omega) (by omega)
  simp only [Nat.add_zero] at hq hr
  simp only [hq,hr,List.map_cons,List.sum_cons,marks_cons_zero]
  change F (d*p) s+(F (d*p) (y+1)+_)+F p s*(F p (y+1)*M)≤
    F (d*p) (s+1)+(F (d*p) y+_)+F p (s+1)*(F p y*M)
  have inc (n : ℕ) : F (d*p) n+increment F (d*p) n = F (d*p) (n+1) :=
    telescoped_increment hd2 _ _
  have hs:=inc s
  have hy:=inc y
  omega

/-- The homogeneous residue requires only the earlier target columns, at
arbitrary arity at least three and all multipliers at least two. -/
theorem homogeneous_step {d p : ℕ} (hd : 3≤d) (hp : 2≤p)
    (prior : EarlierColumns d (by omega) (d*p)) : ExtremeStep d (by omega) (d*p) := by
  intro s x mid len gap bounds _ _
  obtain ⟨hq,_⟩:=quotient_remainder d p 0 (by omega) (by omega)
  simp only [Nat.add_zero] at hq
  have dp:=Nat.mul_le_mul_right p hd
  by_cases ps : p≤s
  · by_cases far : (d-1)*p*(s+p)+x≤(d-1)*p*x
    · exact pure_far hd hp prior ps gap far mid len (fun t h=>(bounds t h).1)
    · right
      let y:=x-1
      have ex : y+1=x := by dsimp [y]; omega
      have h:=pure_transfer (y:=y) hd hp prior ps (by omega) mid len (fun t h=>(bounds t h).1) (by rw [ex]; omega)
      rwa [ex] at h
  · left
    apply FarRoot.vacant_dominated (by omega) (by omega) (x::mid)
    rw [hq]
    omega

theorem homogeneous_numeric {d p : ℕ} (hd : 3≤d) (hp : 2≤p)
    (prior : EarlierColumns d (by omega) (d*p)) : NumericAt d (by omega) (d*p) := by
  have dp:=Nat.mul_le_mul_right p hd
  exact numeric_at_of_extreme_step (by omega) (by omega) (homogeneous_step hd hp prior)

end Dary.Carry.Dense
