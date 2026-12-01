import Dary.CarryTailSpread
namespace Dary.Carry.Tail
open Profile Root

/-- A product of i consecutive factors in the +1 or the -1 direction. -/
def consecutive (n a : ℚ) : ℕ→ℚ
  | 0 => 1
  | i+1 => consecutive n a i*(n+a*i)

theorem consecutive_pos (n a : ℚ) (i : ℕ) (pos : ∀r:ℕ,r<i → 0<n+a*r) : 0<consecutive n a i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos (ih fun r h=>pos r (by omega)) (pos i (by omega))

theorem compare_factors (l h a B : ℚ) (i : ℕ) (bn : 0≤B)
    (low : ∀r:ℕ,r<i → 0≤l+a*r) (compare : ∀r:ℕ,r<i → B*(l+a*r)≤h+a*r) :
    B^i*consecutive l a i≤consecutive h a i := by
  induction i with
  | zero => simp [consecutive]
  | succ i ih =>
    have old:=ih (fun r hr=>low r (by omega)) (fun r hr=>compare r (by omega))
    have lpos (j : ℕ) (hj : j≤i) : 0≤consecutive l a j := by
      induction j with
      | zero => exact zero_le_one
      | succ j ih' => exact mul_nonneg (ih' (by omega)) (low j (by omega))
    have next:=compare i (by omega)
    have h:=mul_le_mul old next (mul_nonneg bn (low i (by omega))) ((mul_nonneg (pow_nonneg bn i) (lpos i le_rfl)).trans old)
    rw [pow_succ,consecutive,consecutive]
    linarith only [h]

private theorem rising_step (n : ℚ) (i : ℕ) : n*consecutive (n+1) 1 i=(n+i)*consecutive n 1 i := by
  induction i with
  | zero => simp [consecutive]
  | succ i ih =>
    simp only [consecutive,Nat.cast_succ,one_mul]
    linarith only [congrArg (fun v=>v*(n+i+1)) ih]

private theorem falling_step (n : ℚ) (i : ℕ) :
    (n+1-i)*consecutive (n+1) (-1) i=(n+1)*consecutive n (-1) i := by
  induction i with
  | zero => simp [consecutive]
  | succ i ih =>
    simp only [consecutive,Nat.cast_succ,neg_one_mul]
    linarith only [congrArg (fun v=>v*(n-i)) ih]

theorem source_lower {d K i a s : ℕ} (hd : 2≤d) (prior : EarlierColumns d hd K) (ip : 0<i) (ik : i<K)
    (as' : a≤s) (L : ℚ) (lp : 1≤L) (room : L*((a:ℚ)+i-1)≤s) :
    L^i*(evenCount d hd i a:ℚ)≤evenCount d hd i s := by
  let f:=fun n=>(evenCount d hd i n:ℚ)
  by_cases silent : a<i
  · rw [evenCount_past _ _ silent,Nat.cast_zero,mul_zero]; exact Nat.cast_nonneg _
  have pos (t : ℕ) (st : a≤t) : 0<consecutive t 1 i :=
    consecutive_pos _ _ _ (fun r _=>by
      have h : (0:ℚ)<t := by exact_mod_cast (show 0<t by omega)
      simp only [one_mul]; positivity)
  have ratio : f a/consecutive a 1 i≤f s/consecutive s 1 i := by
    clear room
    induction s,as' using Nat.le_induction with
    | base => rfl
    | succ t at' ih =>
      have hst : 0<(t:ℚ) := by exact_mod_cast (show 0<t by omega)
      have clone:=FarRoot.clone_prior hd prior ip ik t
      have c : ((t:ℚ)+i)*f t≤t*f (t+1) := by dsimp only [f]; exact_mod_cast clone
      have range :=rising_step (t:ℚ) i
      apply ih.trans
      apply (div_le_div_iff₀ (pos t at') (pos (t+1) (by omega))).2
      apply le_of_mul_le_mul_left _ hst
      simp only [Nat.cast_succ]
      calc
        (t:ℚ)*(f t*consecutive (t+1:ℚ) 1 i)=f t*(t*consecutive (t+1:ℚ) 1 i) := by ring1
        _ = ((t:ℚ)+i)*f t*consecutive (t:ℚ) 1 i := by rw [range]; ring1
        _ ≤ (t:ℚ)*f (t+1)*consecutive (t:ℚ) 1 i := mul_le_mul_of_nonneg_right c (pos t at').le
        _ = _ := by ring1
  have cl:=(div_le_div_iff₀ (pos a le_rfl) (pos s as')).1 ratio
  have bound:= compare_factors a s 1 L i (zero_le_one.trans lp)
    (fun r _=>by simp only [one_mul]; positivity) (fun r h=>by
      have h' : (r:ℚ)+1≤i := by exact_mod_cast h
      have c:=mul_le_mul_of_nonneg_left (show (a:ℚ)+r≤a+i-1 by linarith) (zero_le_one.trans lp)
      simp only [one_mul]
      linarith)
  apply le_of_mul_le_mul_right _ (pos a le_rfl)
  have b:=mul_le_mul_of_nonneg_left bound (show 0≤f a from Nat.cast_nonneg _)
  change L^i*f a*consecutive a 1 i≤f s*consecutive a 1 i
  linarith only [b,cl]

theorem source_upper {d K i s t : ℕ} (hd : 2≤d) (prior : EarlierColumns d hd K) (ip : 0<i) (ik : i<K)
    (is' : i≤s) (st : s≤t) (U : ℚ) (un : 1≤U) (room : (t:ℚ)-i+1≤U*((s:ℚ)-i+1)) :
    (evenCount d hd i t:ℚ)≤U^i*(evenCount d hd i s:ℚ) := by
  let f:=fun n=>(evenCount d hd i n:ℚ)
  have pos (a : ℕ) (sa : s≤a) : 0<consecutive a (-1) i :=
    consecutive_pos _ _ _ (fun r h=>by
      have z : (r:ℚ)<a := by exact_mod_cast (show r<a by omega)
      linarith)
  have ratio : f t/consecutive t (-1) i≤f s/consecutive s (-1) i := by
    clear room
    induction t,st using Nat.le_induction with
    | base => rfl
    | succ n sn ih =>
      have del:=FarRoot.delete_prior hd prior ip ik (show 0<n+1 by omega)
      rw [Nat.add_sub_cancel] at del
      have dl : ((n:ℚ)+1-i)*f (n+1)≤((n:ℚ)+1)*f n := by
        rw [←Nat.cast_succ,←Nat.cast_sub (show i≤n+1 by omega)]
        dsimp only [f]; exact_mod_cast del
      have dn : 0<(n:ℚ)+1-i := by
        have zz : (i:ℚ)≤n := by exact_mod_cast (show i≤n by omega)
        linarith
      apply le_trans _ ih
      apply (div_le_div_iff₀ (pos (n+1) (by omega)) (pos n sn)).2
      apply le_of_mul_le_mul_left _ dn
      simp only [Nat.cast_succ]
      calc
        _ = ((n:ℚ)+1-i)*f (n+1)*consecutive (n:ℚ) (-1) i := by ring1
        _ ≤ ((n:ℚ)+1)*f n*consecutive (n:ℚ) (-1) i := mul_le_mul_of_nonneg_right dl (pos n sn).le
        _ = f n*(((n:ℚ)+1)*consecutive (n:ℚ) (-1) i) := by ring1
        _ = _ := by rw [←falling_step]; ring1
  have cl:=(div_le_div_iff₀ (pos t st) (pos s le_rfl)).1 ratio
  have bound:=compare_factors t s (-1) (1/U) i (div_nonneg zero_le_one (zero_le_one.trans un))
    (fun r hr=>by have z : (r:ℚ)<t := by exact_mod_cast (show r<t by omega)
                  linarith)
    (fun r hr=>by
      have rr : (r:ℚ)+1≤i := by exact_mod_cast hr
      have h:=mul_nonneg (show 0≤U-1 by linarith) (show 0≤(i:ℚ)-1-r by linarith)
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (by linarith : 0<U)]
      linarith only [h,room])
  have q := mul_le_mul_of_nonneg_left bound (pow_nonneg (zero_le_one.trans un) i)
  rw [one_div,inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_pos (by linarith : 0<U) i).ne',one_mul] at q
  have all:=mul_le_mul_of_nonneg_left q (show 0≤f s from Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (pos s le_rfl)
  change f t*consecutive s (-1) i≤U^i*f s*consecutive s (-1) i
  linarith only [cl,all]

end Dary.Carry.Tail
