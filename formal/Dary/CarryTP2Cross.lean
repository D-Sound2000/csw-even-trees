import Dary.CarryTP2Rows

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial

theorem marks_pos {rows : List Row} (hr : ∀ r∈rows,0<r.1 ∧ 0<r.2) (j : ℕ) (hj : j≤rows.length) :
    0<marks rows j := by
  induction rows generalizing j with
  | nil =>
    have e : j=0 := by simpa using hj
    subst j
    decide
  | cons x xs ih =>
    have h := hr x (by simp)
    have tail := ih (fun y hy=>hr y (List.mem_cons_of_mem x hy))
    cases j with
    | zero => exact Nat.mul_pos h.1 (tail 0 (by omega))
    | succ j => exact Nat.add_pos_right _ (Nat.mul_pos h.2 (tail j (by simpa using hj)))

theorem change_rate (x y : Row) (xs : List Row) (b : ℕ)
    (hx : 0<x.1 ∧ 0<x.2) (den : 0<coeff (x::xs) b) :
    coeff (y::xs) b / coeff (x::xs) b =
      (y.1:ℚ)/x.1 + marginal (coeff (x::xs)) (x,xs) b*((y.2:ℚ)/x.2-y.1/x.1) := by
  have f : (0:ℚ)<x.1 := by exact_mod_cast hx.1
  have g : (0:ℚ)<x.2 := by exact_mod_cast hx.2
  unfold marginal
  have eq := coeff_cons x xs (b:ℤ)
  rw [coeff_cons y xs]
  field_simp [f.ne',g.ne',den.ne']
  rw [eq]
  ring1

theorem crossing_reserve (x y : Row) (xs : List Row) (b d p q n : ℕ)
    (dlen : xs.length+1=d) (hb : b<d) (hq : 0<q) (hn : d*q≤n)
    (hx : 0<x.1 ∧ 0<x.2) (hrow : x.1≤y.1 ∧ x.2≤y.2)
    (members : ∀ z∈xs,z=x ∨ z=y)
    (upper : y.1≤2*x.1 ∧ y.2≤2*x.2)
    (reserve : 1/(2:ℚ)^p ≤ (q:ℚ)*((y.2:ℚ)/x.2-y.1/x.1)) :
    let C:=fun v => coeff (x::xs) (v:ℕ)
    let H:=fun v => coeff (y::xs) (v:ℕ)
    (∀ v, v≤d → 0<C v ∧ H v/C v ≤2) ∧
    1/(2*(2:ℚ)^p) ≤ (n:ℚ)*(H (b+1)/C (b+1)-H b/C b) := by
  let T:=coeff (x::xs)
  let U:=coeff (y::xs)
  let P:=marginal T (x,xs)
  let delta:ℚ := (y.2:ℚ)/x.2-y.1/x.1
  change 1/(2:ℚ)^p ≤ q*delta at reserve
  have Hq : (0:ℚ)<q := by exact_mod_cast hq
  have pow : (0:ℚ)<(2:ℚ)^p := pow_pos (by norm_num) _
  have pos : 0<delta := by
    have h := (one_div_pos.mpr pow).trans_le reserve
    exact pos_of_mul_pos_right h Hq.le
  have f : (0:ℚ)<x.1 := by exact_mod_cast hx.1
  have g : (0:ℚ)<x.2 := by exact_mod_cast hx.2
  have ord : x.2*y.1≤x.1*y.2 := by
    have h := (div_le_div_iff₀ f g).mp (le_of_lt (sub_pos.mp pos))
    exact_mod_cast (show (x.2:ℚ)*y.1≤x.1*y.2 by linarith only [h])
  have yn : 0<y.1 ∧ 0<y.2 := ⟨hx.1.trans_le hrow.1,hx.2.trans_le hrow.2⟩
  have sn (z : Row) (hz : z∈xs) : 0<z.1 ∧ 0<z.2 := by
    rcases members z hz with rfl|rfl <;> assumption
  have pc (v : ℕ) (hv : v≤d) : 0<T v := by
    dsimp only [T]
    rw [coeff_nat]
    exact_mod_cast marks_pos (rows:=x::xs) (by intro z hz; rcases List.mem_cons.mp hz with rfl|h; exact hx; exact sn _ h) v
      (by simpa only [List.length_cons,dlen] using hv)
  have rates (i : ℕ) (hi : i≤d) : U i/T i = (y.1:ℚ)/x.1 + P i*delta :=
    change_rate x y xs i hx (pc i hi)
  have lim : ∀ z∈xs,(x.1:ℚ)*z.2 ≤ 2*(x.2*z.1) := by
    intro z hz
    rcases members z hz with hxz|hyz
    · rw [hxz]
      nlinarith only [mul_nonneg f.le g.le]
    · rw [hyz]
      have a := Nat.mul_le_mul_left x.1 upper.2
      have b := Nat.mul_le_mul_left (2*x.2) hrow.1
      exact_mod_cast (show x.1*y.2≤2*(x.2*y.1) by nlinarith only [a,b])
  have MG := minimum_gap x xs b 2 (by norm_num) hx.2
    (fun z h=>(sn z h).1) (by intro z hz; rcases members z hz with rfl|rfl; simp [mul_comm]; exact ord)
    lim (pc b hb.le) (pc (b+1) (by omega))
  have ld : (xs.length:ℚ)+1=d := by exact_mod_cast dlen
  dsimp only at MG
  rw [ld] at MG
  change 1≤(d:ℚ)*2*(P (b+1)-P b) at MG
  constructor
  · intro v hv
    refine ⟨pc v hv, (div_le_iff₀ (pc v hv)).mpr ?_⟩
    change U v≤2*T v
    have h₀ := mul_le_mul_of_nonneg_right (show (y.1:ℚ)≤2*x.1 by exact_mod_cast upper.1) (coeff_pos xs (v:ℤ))
    have h₁ := mul_le_mul_of_nonneg_right (show (y.2:ℚ)≤2*x.2 by exact_mod_cast upper.2) (coeff_pos xs ((v:ℤ)-1))
    simp only [U,T,coeff_cons]
    linarith only [h₀,h₁]
  · change 1/(2*(2:ℚ)^p) ≤ (n:ℚ)*(U (b+1:ℕ)/T (b+1:ℕ)-U b/T b)
    rw [rates (b+1) (by omega),rates b hb.le]
    have hd : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
    have dP : 0≤P (b+1)-P b := sub_nonneg.mpr (marginal_mono x xs (b:ℤ) (pc b hb.le) (by simpa only [Nat.cast_succ] using pc (b+1) (by omega)))
    have N : (d:ℚ)*q≤n := by exact_mod_cast hn
    have yq : 1≤(2:ℚ)^p*(q*delta) := by
      have h := (div_le_iff₀ pow).mp reserve
      linarith only [h]
    have fee := mul_le_mul MG yq (by norm_num : (0:ℚ)≤1) (by linarith only [MG])
    have compare := mul_le_mul_of_nonneg_right N
      (mul_nonneg (mul_nonneg dP pos.le) (mul_nonneg (by norm_num : (0:ℚ)≤2) pow.le))
    apply (div_le_iff₀ (mul_pos (by norm_num) pow)).mpr
    simp only [Nat.cast_succ] at fee compare ⊢
    calc
      (1:ℚ) ≤ (d:ℚ)*2*(P (b+1)-P b)*((2:ℚ)^p*(q*delta)) := by simpa only [one_mul] using fee
      _ = d*q*((P (b+1)-P b)*delta*(2*(2:ℚ)^p)) := by ring1
      _ ≤ _ := compare
      _ = _ := by ring1

end Dary.Carry.TP
