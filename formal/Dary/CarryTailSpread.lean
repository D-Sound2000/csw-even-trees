import Dary.CarryTailPower
import Dary.RootScaleBudget
import Dary.CarryTP2
namespace Dary.Carry.Tail
open Profile Root Root.Scale

def stepRate (j s : ℚ) := (s+j^2)/(s^2-j^2)

theorem stepRate_nonneg {j s : ℚ} (hj : 0≤j) (hs : j<s) : 0≤stepRate j s := by
  apply div_nonneg (add_nonneg (hj.trans hs.le) (sq_nonneg j))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) (add_nonneg (hj.trans hs.le) hj)]

theorem rate_controls {j s t : ℚ} (hj : 0≤j) (js : j<s) (st : s≤t) :
    t*(t+1)≤(1+stepRate j s)*(t^2-j^2) := by
  have den : 0<s^2-j^2 := by
    nlinarith only [mul_pos (sub_pos.mpr js) (add_pos_of_pos_of_nonneg (hj.trans_lt js) hj)]
  have unit : stepRate j s*(s^2-j^2)=s+j^2 := div_mul_cancel₀ _ den.ne'
  have compare : (t+j^2)*(s^2-j^2)≤(s+j^2)*(t^2-j^2) := by
    have nn : 0≤s*t+j^2*(t+s+1) := by
      have a:=hj.trans js.le
      have b:=a.trans st
      positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr st) nn]
  apply le_of_mul_le_mul_right _ den
  have e:=congrArg (fun v=>(t^2-j^2)*v) unit
  dsimp only at e
  linarith only [e,compare]

private theorem ratio_step {s t j f g F G : ℚ} (js : j<s) (st : s≤t) (j0 : 0≤j)
    (f0 : 0<f) (F0 : 0<F) (g0 : 0≤g) (G0 : 0≤G)
    (clone : (t+j)*f≤t*F) (delete : (t-j)*G≤(t+1)*g) :
    G/F≤(1+stepRate j s)*(g/f) := by
  have tj : j<t := js.trans_le st
  have den : 0<t^2-j^2 := by
    nlinarith only [mul_pos (sub_pos.mpr tj) (add_pos_of_pos_of_nonneg (j0.trans_lt tj) j0)]
  have H:=mul_le_mul delete clone (mul_nonneg (add_nonneg (j0.trans tj.le) j0) f0.le)
    (mul_nonneg (show 0≤t+1 by linarith) g0)
  have coef:=mul_le_mul_of_nonneg_right (rate_controls j0 js st) (mul_nonneg g0 F0.le)
  rw [←mul_div_assoc,div_le_div_iff₀ F0 f0]
  apply le_of_mul_le_mul_left _ den
  linarith only [H,coef]

theorem source_step {d K j s t : ℕ} (hd : 2≤d) (prior : EarlierColumns d hd K) (hj : 0<j)
    (pk : j+1<K) (js : j<s) (st : s≤t) :
    widthRatio (evenCount d hd) j (t+1)≤(1+stepRate j s)*widthRatio (evenCount d hd) j t := by
  let F:=evenCount d hd
  have clone:=FarRoot.clone_prior hd prior hj (by omega : j<K) t
  have delete:=FarRoot.delete_prior hd prior (by omega : 0<j+1) pk (show 0<t+1 by omega)
  rw [Nat.add_sub_cancel] at delete
  have dx : (((t:ℚ)-j))*(F (j+1) (t+1):ℚ)≤((t:ℚ)+1)*(F (j+1) t:ℚ) := by
    have e : t+1-(j+1)=t-j := by omega
    rw [e] at delete
    rw [←Nat.cast_sub (by omega : j≤t)]
    exact_mod_cast delete
  apply ratio_step (by exact_mod_cast js) (by exact_mod_cast st) (Nat.cast_nonneg _)
    _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ dx
  · exact_mod_cast (evenCount_positive_iff hd j t).2 (by omega)
  · exact_mod_cast (evenCount_positive_iff hd j (t+1)).2 (by omega)
  · exact_mod_cast clone

theorem source_spread {d K j s x : ℕ} (hd : 2≤d) (prior : EarlierColumns d hd K) (hj : 0<j)
    (pk : j+1<K) (js : j<s) (sx : s≤x) :
    widthRatio (evenCount d hd) j x≤(1+stepRate j s)^(x-s)*widthRatio (evenCount d hd) j s := by
  have base : (0:ℚ)≤1+stepRate j s := add_nonneg zero_le_one (stepRate_nonneg (Nat.cast_nonneg _) (by exact_mod_cast js))
  induction x,sx using Nat.le_induction with
  | base => simp
  | succ t st ih =>
    rw [show t+1-s=(t-s)+1 by omega,pow_succ']
    exact (source_step hd prior hj pk js st).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih base)
end Dary.Carry.Tail
