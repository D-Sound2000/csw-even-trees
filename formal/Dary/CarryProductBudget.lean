import Dary.CarryDenseTransfer

namespace Dary.Carry.Dense
open Profile

private theorem sequence_rise (a : ℕ→ℚ) {s n : ℕ} (ns : n≤s)
    (h : ∀t, t<s → a t≤a (t+1)) : a n≤a s := by
  induction s,ns using Nat.le_induction with
  | base => rfl
  | succ s _ ih => exact (ih (fun i hi=>h i (by omega))).trans (h s (by omega))

private theorem sequence_fall (a : ℕ→ℚ) {s n : ℕ} (ns : s≤n)
    (h : ∀t, s≤t → a (t+1)≤a t) : a n≤a s := by
  induction n,ns using Nat.le_induction with
  | base => rfl
  | succ n sn ih => exact (h n sn).trans ih

/-- Every capacity, including unsupported capacities, lies below the same
geometric envelope fixed by the two successive counts at s and s+1. -/
theorem envelope (f : ℕ→ℚ) (s : ℕ) (pos : 0<f s) (up : f s≤f (s+1))
    (lc : ∀ t u, t≤u → f t*f (u+1)≤f (t+1)*f u) (n : ℕ) :
    let L:=f (s+1)/f s
    f n≤(f s/L^s)*L^n := by
  let L:=f (s+1)/f s
  have lpos : 0<L := div_pos (pos.trans_le up) pos
  let a t:=f t/L^t
  have peak : a n≤a s := by
    rcases le_total n s with ns|sn
    · apply sequence_rise a ns
      intro t ts
      apply (div_le_div_iff₀ (pow_pos lpos _) (pow_pos lpos _)).2
      have step : f t*L≤f (t+1) := by
        rw [show f t*L=(f t*f (s+1))/f s from (mul_div_assoc _ _ _).symm,div_le_iff₀ pos]
        exact lc t s ts.le
      have h:=mul_le_mul_of_nonneg_right step (pow_pos lpos t).le
      rw [pow_succ]
      linarith only [h]
    · apply sequence_fall a sn
      intro t st
      apply (div_le_div_iff₀ (pow_pos lpos _) (pow_pos lpos _)).2
      have step : f (t+1)≤f t*L := by
        rw [show f t*L=(f t*f (s+1))/f s from (mul_div_assoc _ _ _).symm,le_div_iff₀ pos]
        have h:=lc s t st
        linarith only [h]
      have h:=mul_le_mul_of_nonneg_right step (pow_pos lpos t).le
      rw [pow_succ]
      linarith only [h]
  exact (div_le_iff₀ (pow_pos lpos _)).1 peak

def product (f : ℕ→ℚ) (xs : List ℕ) := (xs.map f).foldr (· * ·) 1

theorem product_nonneg (f : ℕ→ℚ) (h : ∀t,0≤f t) (xs : List ℕ) : 0≤product f xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons a xs ih => exact mul_nonneg (h a) ih

/-- Product of a scalar envelope on the exact list of static capacities. -/
private theorem envelope_product (f : ℕ→ℚ) (A L : ℚ) (hf : ∀t,0≤f t)
    (ha : 0≤A) (hl : 0≤L) (env : ∀t, f t≤A*L^t) (xs : List ℕ) :
    product f xs≤A^xs.length*L^xs.sum := by
  induction xs with
  | nil => simp [product]
  | cons a l ih =>
    simp only [product,List.map_cons,List.foldr_cons,List.length_cons,List.sum_cons,pow_add,pow_succ]
    have h:=mul_le_mul (env a) ih (product_nonneg f hf l) (mul_nonneg ha (pow_nonneg hl a))
    calc
      _ ≤ _ := h
      _ = _ := by ring1

/-- Exact denominator-safe amplification estimate with an arbitrary amount of
unspent total capacity. Its sources are lower-width extremality, local
log-concavity, and cloning of an actual leaf. -/
theorem product_budget {d K p s D : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hp : 0<p) (pk : p+1<K) (ps : p≤s) (xs : List ℕ) (slack : xs.sum+D≤s*xs.length) :
    let f:=fun n=>(evenCount d (show 2≤d by omega) p n:ℚ)
    (1+(p:ℚ)/s)^D*product f xs≤f s^xs.length := by
  let F:=evenCount d (show 2≤d by omega)
  let f:=fun n=>(F p n:ℚ)
  let L:=f (s+1)/f s
  let A:=f s/L^s
  have spos : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have pos : 0<f s := by dsimp [f,F]; exact_mod_cast (evenCount_positive_iff (show 2≤d by omega) p s).2 ps
  have up : f s≤f (s+1) := by dsimp [f,F]; exact_mod_cast evenCount_mono_step (show 2≤d by omega) s p
  have one : 1≤L := (le_div_iff₀ pos).mpr (by simpa using up)
  have lp : 0<L := zero_lt_one.trans_le one
  have ann : 0≤A := div_nonneg pos.le (pow_pos lp s).le
  have lc (t u : ℕ) (tu : t≤u) : f t*f (u+1)≤f (t+1)*f u := by
    dsimp only [f,F]
    exact_mod_cast (scalar_exchanges hd prior hp pk tu).1
  have H:=envelope_product f A L (fun t=>Nat.cast_nonneg _) ann lp.le (envelope f s pos up lc) xs
  have clone := Root.FarRoot.clone_prior (show 2≤d by omega) prior hp (by omega : p<K) s
  have norm : 1+(p:ℚ)/s ≤ L := by
    apply (le_div_iff₀ pos).mpr
    have h : ((s:ℚ)+p)*f s≤s*f (s+1) := by dsimp [f,F]; exact_mod_cast clone
    apply le_of_mul_le_mul_left _ spos
    have e : (s:ℚ)*((1+(p:ℚ)/s)*f s)=((s:ℚ)+p)*f s := by field_simp <;> ring1
    rw [e]
    exact h
  have power :=pow_le_pow_left₀ (show (0:ℚ)≤1+(p:ℚ)/s from add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) spos.le)) norm D
  have count : 0≤product f xs := product_nonneg f (fun _=>Nat.cast_nonneg _) xs
  have eqA : A*L^s=f s := div_mul_cancel₀ _ (pow_pos lp s).ne'
  change _≤f s^xs.length
  calc
    _ ≤ L^D*(A^xs.length*L^xs.sum) := mul_le_mul power H count (pow_nonneg lp.le D)
    _ = A^xs.length*L^(xs.sum+D) := by rw [pow_add]; ring1
    _ ≤ A^xs.length*L^(s*xs.length) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one slack) (pow_nonneg ann _)
    _ = f s^xs.length := by rw [pow_mul,←mul_pow,eqA]

end Dary.Carry.Dense
