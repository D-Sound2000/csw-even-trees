import Dary.CarryTailWidth
import Dary.CarryTailIncidence
import Dary.RootAmplifiedTransfer
import Dary.RootGeometry
namespace Dary.Carry.Tail
open Profile Root Root.Scale

theorem static_linear {d t x a h : ℕ} (hd : 2≤d) (subd : h≤d) (tx : t+2≤x)
    (ha : a∈staticCap d (t+1)) : h*a+2≤x+h := by
  by_cases z : a=0
  · subst a; simp; omega
  have cap:=Geometry.static_cap_ceiling hd ha
  have prev : d*(a-1)<t+1 := by
    by_contra! bad
    have too:=(ceilQ_le_iff (by omega : 0<d)).2 bad
    omega
  have sm:=Nat.mul_le_mul_right (a-1) subd
  have eq:=congrArg (fun i=>h*i) (show a=a-1+1 by omega)
  simp only [Nat.mul_add,Nat.mul_one] at eq
  omega

private theorem product_lower (f : ℕ→ℚ) (s : ℕ) (xs : List ℕ) (H : ℚ)
    (nn : ∀i,0≤f i) (hn : 0≤H) (single : ∀i∈xs,H*f i≤f s) :
    H^xs.length*Dense.product f xs≤f s^xs.length := by
  induction xs with
  | nil => simp [Dense.product]
  | cons a xs ih =>
    rw [List.length_cons,pow_succ',pow_succ']
    change H*H^xs.length*(f a*Dense.product f xs)≤f s*f s^xs.length
    have g:=mul_le_mul (single a (by simp)) (ih fun i hi=>single i (by simp [hi]))
      (mul_nonneg (pow_nonneg hn _) (Dense.product_nonneg f nn xs)) (nn s)
    linarith only [g]

theorem paid_power {rho B U L : ℚ} {i p h d : ℕ} (rp : rho≤2) (lp : 1≤L) (up : 0≤U)
    (bp : 1≤B) (slots : h≤d-2) (width : i≤p) (ratio : B*U≤L^h) (credit : 4≤(2-rho)*B^i) :
    4*U^p≤(2-rho)*(L^p)^(d-2) := by
  have zero : 0≤2-rho := sub_nonneg.mpr rp
  have bn:=zero_le_one.trans bp
  have uu:=pow_nonneg up p
  have w:=pow_le_pow_right₀ bp width
  have maxB:=credit.trans (mul_le_mul_of_nonneg_left w zero)
  have p0:=pow_le_pow_left₀ (mul_nonneg bn up) ratio p
  rw [mul_pow,←pow_mul,Nat.mul_comm,pow_mul] at p0
  have room : (L^p)^h≤(L^p)^(d-2) :=pow_le_pow_right₀ (one_le_pow₀ lp) slots
  have h1:=mul_le_mul_of_nonneg_right maxB uu
  have h2:=mul_le_mul_of_nonneg_left (p0.trans room) zero
  linarith only [h1,h2]

/-- A uniform light-column payment. All inequalities apply to the actual
finite host counts, using the scalar clone and delete growth at p. -/
theorem transfer_of_rates {d k s y : ℕ} (hd : 3≤d) (prior : EarlierColumns d (by omega) k)
    (mid : List ℕ) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hj : 0<k/d) (hK : k/d+1<k) (support : k/d+1≤s)
    (rho L U : ℚ) (r2 : rho≤2) (lp : 1≤L) (up : 1≤U)
    (spread : widthRatio (evenCount d (by omega)) (k/d) (y+1)≤rho*widthRatio (evenCount d (by omega)) (k/d) s)
    (localCap : ∀t,s≤t → t<y → ∀a∈staticCap d (t+1), a≤s ∧ L*((a:ℚ)+(k/d:ℕ)-1)≤s)
    (upper : ∀t,s≤t → t<y → (t:ℚ)-(k/d:ℕ)+1 ≤ U*((s:ℚ)-(k/d:ℕ)+1))
    (num : 4*U^(k/d)≤(2-rho)*(L^(k/d))^(d-2)) :
    partitionScore d (by omega) k (s::(y+1)::mid)≤partitionScore d (by omega) k ((s+1)::y::mid) := by
  let p:=k/d
  let f:=fun n=>(evenCount d (show 2≤d by omega) p n:ℚ)
  apply Telescope.source_mass_transfer hd prior mid len range sy hj hK support rho r2 spread
    (fun t hs hy a ha=>(localCap t hs hy a ha).1)
  dsimp only
  intro t hs hy
  let xs:=staticCap d (t+1)
  have size : xs.length=d-2 := static_length (by omega) _
  have slots:=product_lower f s xs (L^p) (fun _=>Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans lp) _) (fun a ha=>source_lower (show 2≤d by omega) prior hj (by omega : p<k)
      (localCap t hs hy a ha).1 L lp (localCap t hs hy a ha).2)
  rw [size] at slots
  have big:=source_upper (show 2≤d by omega) prior hj (by omega : p<k) (by omega : p≤s) hs U up (upper t hs hy)
  change f t≤U^p*f s at big
  have nn : 0≤Dense.product f xs := Dense.product_nonneg _ (fun _=>Nat.cast_nonneg _) _
  have fs : 0≤f s := Nat.cast_nonneg _
  have a:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big (by norm_num : (0:ℚ)≤4)) nn
  have b:=mul_le_mul_of_nonneg_right num (mul_nonneg fs nn)
  have c:=mul_le_mul_of_nonneg_left slots (mul_nonneg (sub_nonneg.mpr r2) fs)
  have e : d-1=(d-2)+1 := by omega
  rw [e,pow_succ]
  change 4*f t*Dense.product f xs≤(2-rho)*(f s^(d-2)*f s)
  dsimp only [p] at *
  linarith only [a,b,c]

end Dary.Carry.Tail
