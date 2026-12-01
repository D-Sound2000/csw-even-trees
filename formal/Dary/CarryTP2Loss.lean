import Dary.CarryTP2Rows
import Dary.RootLoss
import Dary.CertTP2Threshold

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial Dary.Root.Loss

theorem split_loss {d K p b : ℕ} (hd : 3≤d) (hp : 1≤p) (hb : b≤d)
    (prior : Root.EarlierColumns d (by omega) K) (hk : p+1<K) (exception : d=3 → 2≤p) (n : ℕ) :
    let hd₂ : 2≤d := by omega
    let k := d*p+b
    let q := n/d
    divisor d k*withinCount d hd₂ k n q ≤ (16*d)*crossCount d hd₂ p b n q ∧
    divisor d k*withinCount d hd₂ k n (q+1) ≤ (16*d)*crossCount d hd₂ p b n (q+1) := by
  let F:=evenCount d (by omega)
  have p₀ := within_to_cross hd hp hb prior hk exception n
  have p₁ := within_to_cross hd hp hb prior hk exception (n+1)
  have cp := capacities_next_split d n (by omega)
  simp only [within,cross,capacities_split d n (by omega),List.map_cons,List.sum_cons] at p₀
  rw [within,cross,sum_perm_nat (cp.map _),marks_perm (cp.map _)] at p₁
  exact ⟨p₀,p₁⟩

theorem divisor_mono (d : ℕ) (hd : 0<d) {u v : ℕ} (h : u≤v) :
    divisor d u≤divisor d v := by
  apply max_le_max_left
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_right hd (Nat.sub_le_sub_right h _)

theorem rate_error {W W' C C' e : ℚ} (hp : 0<C) (hn : 0≤C') (hW : 0≤W) (hnW : 0≤W')
    (he : 0≤e) (hw : W≤e*C) (hw' : W'≤e*C') (growth : C'/C≤2) :
    C'/C-2*e ≤ (W'+C')/(W+C) ∧ (W'+C')/(W+C) ≤ C'/C+2*e := by
  have den := add_pos_of_nonneg_of_pos hW hp
  have G : C'≤2*C := (div_le_iff₀ hp).mp growth
  have r : 0≤C'/C := div_nonneg hn hp.le
  have eq := div_mul_cancel₀ C' hp.ne'
  constructor
  · apply (le_div_iff₀ den).mpr
    have a := mul_le_mul_of_nonneg_left hw r
    have b := mul_nonneg he hW
    have g := mul_le_mul_of_nonneg_left G he
    have z := congrArg (fun t=>e*t) eq
    dsimp at z
    linarith only [a,b,z,eq,g,hnW]
  · apply (div_le_iff₀ den).mpr
    have a := mul_nonneg r hW
    have b := mul_nonneg he hW
    have g := mul_le_mul_of_nonneg_left G he
    linarith only [a,b,g,eq,hw']

/-- Lower the crossing-only gap by the two normalized growth errors.
The threshold 512*j²*d*2^p pays the 4n epsilon loss. -/
theorem perturbed_reserve {d p j n : ℕ} {N : ℕ} {f g f' g' w v w' v' : ℚ}
    (D : 512*j^2*d*2^p≤N) (dpos : 0<d) (jpos : 0<j) (nj : n<2*j*j)
    (gapSize : p+2≤j)
    (f0 : 0<f) (g0 : 0<g) (f1 : 0≤f') (g1 : 0≤g')
    (w0 : 0≤w) (v0 : 0≤v) (w1 : 0≤w') (v1 : 0≤v')
    (fw : (N:ℚ)*w≤(16*d)*f) (gv : (N:ℚ)*v≤(16*d)*g)
    (fw' : (N:ℚ)*w'≤(16*d)*f') (gv' : (N:ℚ)*v'≤(16*d)*g')
    (hf : f'/f ≤2) (hg : g'/g≤2)
    (reserve : 1/(2*(2:ℚ)^p) ≤ (n:ℚ)*(g'/g-f'/f)) :
    1/(2:ℚ)^j ≤ (n:ℚ)*((v'+g')/(v+g)-(w'+f')/(w+f)) := by
  have HD : 0<N := by
    have h : 0<512*j^2*d*2^p := by positivity
    omega
  have den : (0:ℚ)<N := by exact_mod_cast HD
  let e:ℚ := (16*d)/N
  have en : 0≤e := div_nonneg (by positivity) den.le
  have frac (x W : ℚ) (h : (N:ℚ)*W≤(16*d)*x) : W≤e*x := by
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ den).mpr
    linarith only [h]
  have a := (rate_error f0 f1 w0 w1 en (frac _ _ fw) (frac _ _ fw') hf).2
  have b := (rate_error g0 g1 v0 v1 en (frac _ _ gv) (frac _ _ gv') hg).1
  have sub := mul_le_mul_of_nonneg_left (sub_le_sub b a) (Nat.cast_nonneg n)
  have size : (n:ℚ)≤2*(j:ℚ)^2 := by
    have h : (n:ℚ)≤2*(j:ℚ)*j := by exact_mod_cast nj.le
    linarith only [h]
  have big : (512:ℚ)*(j:ℚ)^2*d*(2:ℚ)^p≤N := by exact_mod_cast D
  have pp : (0:ℚ)<(2:ℚ)^p := pow_pos (by norm_num) _
  have bigpow : 4*(2:ℚ)^p≤(2:ℚ)^j := by
    have h := pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) gapSize
    rw [pow_add] at h
    linarith only [h]
  have room : 4*(n:ℚ)*e ≤ 1/(4*(2:ℚ)^p) := by
    dsimp [e]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ den (mul_pos (by norm_num) pp)).mpr
    have h := mul_le_mul_of_nonneg_right size (mul_nonneg (Nat.cast_nonneg d) pp.le)
    linarith only [h,big]
  have inc : 1/(2:ℚ)^j≤1/(4*(2:ℚ)^p) := by
    apply (div_le_div_iff₀ (pow_pos (by norm_num) _) (mul_pos (by norm_num) pp)).mpr
    simpa using bigpow
  have divs : 1/(2*(2:ℚ)^p)=1/(4*(2:ℚ)^p)+1/(4*(2:ℚ)^p) := by
    field_simp [pp.ne']; ring1
  linarith only [inc,divs,room,reserve,sub]

end Dary.Carry.TP
