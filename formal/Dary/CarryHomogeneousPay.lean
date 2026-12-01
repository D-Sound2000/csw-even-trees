import Dary.CarryHomogeneousFar
import Dary.RootPaidSource

namespace Dary.Carry.Dense
open Profile Root
open Root.Telescope

theorem marks_product (f g : ℕ→ℚ) (xs : List ℕ) :
    rationalMarks (xs.map fun i=>(f i,g i)) 0 = product f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a*rationalMarks _ 0=f a*product f xs
    rw [ih]

theorem lower_product (f : ℕ→ℚ) (s : ℕ) (xs : List ℕ) (hs : 0≤f s) (lo : ∀i∈xs,f s≤f i) :
    f s^xs.length≤product f xs := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (lo _ (by simp)) (ih (fun i hi=>lo i (by simp [hi]))) (pow_nonneg hs _)
      (hs.trans (lo _ (by simp)))

private theorem scalar_tel (f v : ℕ→ℚ) (P : ℚ) {s y : ℕ} (sy : s≤y)
    (pos : ∀t, s≤t → f t≠0)
    (pay : ∀t, s≤t → t<y → v (t+1)-v t≤P*f s*f y*(curvature f t/(f t*f (t+1)))) :
    v y-v s≤P*(f (s+1)*f y-f s*f (y+1)) := by
  have cash:=telescope_pay (fun t=>P*f s*f y*rate f t) v sy (fun t hs hy=>by
    change _≤P*f s*f y*rate f t-P*f s*f y*rate f (t+1)
    rw [←mul_sub,scalar_step _ _ (pos _ hs) (pos _ (by omega))]
    exact pay _ hs hy)
  have h : P*f s*f y*rate f s-P*f s*f y*rate f y=P*(f (s+1)*f y-f s*f (y+1)) := by
    unfold rate
    field_simp [pos s le_rfl,pos y sy] <;> ring1
  rwa [h] at cash

theorem pure_local_pay {d p s y : ℕ} (hd : 3≤d) (hp : 2≤p) (prior : EarlierColumns d (by omega) (d*p))
    (ps : p≤s) (sy : s≤y) (mid : List ℕ) (len : mid.length+2=d) (lo : ∀i∈mid,s≤i)
    (available : ∀t, s≤t → t<y → t+(staticCap d (t+1)).sum≤(d-1)*s) :
    let F:=evenCount d (show 2≤d by omega)
    let f:=fun t=>(F p t:ℚ)
    (increment F (d*p) y:ℚ)-(increment F (d*p) s:ℚ) ≤
      product f mid*(f (s+1)*f y-f s*f (y+1)) := by
  let hd2 : 2≤d := by omega
  let F:=evenCount d hd2
  let f:=fun t=>(F p t:ℚ)
  let g:=fun t=>(F (p+1) t:ℚ)
  have p3:=Nat.mul_le_mul_right p hd
  have pk : p+1<d*p := by omega
  have pos (t : ℕ) (st : s≤t) : 0<f t := by
    dsimp only [f,F]; exact_mod_cast (evenCount_positive_iff hd2 p t).2 (by omega)
  have mono (a b : ℕ) (ab : a≤b) : f a≤f b := by
    dsimp only [f,F]; exact_mod_cast evenCount_mono hd2 p ab
  have prodLo:=lower_product f s mid (pos s le_rfl).le (fun t h=>mono _ _ (lo _ h))
  apply scalar_tel f _ _ sy (fun t h=>(pos t h).ne')
  intro t st ty
  let xs:=staticCap d (t+1)
  have sz : (t::xs).length=d-1 := by simp only [List.length_cons,xs,static_length hd2]; omega
  have budget :=product_budget (D:=0) hd prior (show 0<p by omega) pk ps (t::xs) (by
    simp only [List.sum_cons,Nat.add_zero,sz]
    rw [Nat.mul_comm]
    exact available _ st ty)
  change (1+(p:ℚ)/s)^0*(f t*product f xs)≤f s^(t::xs).length at budget
  rw [pow_zero,one_mul,sz,show d-1=mid.length+1 by omega,pow_succ] at budget
  have ample := budget.trans (mul_le_mul_of_nonneg_right prodLo (pos s le_rfl).le)
  have booked : (product f xs)*(f t*f (t+1)) ≤ product f mid *f s*f y := by
    have h:=mul_le_mul ample (mono _ _ (by omega : t+1≤y)) (pos _ (by omega : s≤t+1)).le
      (mul_nonneg (product_nonneg f (fun _=>Nat.cast_nonneg _) mid) (pos s le_rfl).le)
    linarith only [h]
  have inner := measured_loss (j:=p) hd prior (show 0<p by omega) pk t 0 (Nat.zero_le _)
  change _≤weightedQuad (rationalMarks (xs.map fun i=>(f i,g i))) 0 (quadAt f g t) at inner
  change _≤rationalMarks (xs.map fun i=>(f i,g i)) 0*curvature f t at inner
  rw [marks_product] at inner
  simp only [Nat.add_zero] at inner
  apply inner.trans
  have cv:= (source_curvatures hd prior (show 0<p by omega) pk t).1
  change 0≤curvature f t at cv
  rw [←mul_div_assoc,le_div_iff₀ (mul_pos (pos t st) (pos _ (by omega)))]
  linarith only [mul_le_mul_of_nonneg_right booked cv]

end Dary.Carry.Dense
