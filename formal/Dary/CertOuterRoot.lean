import Dary.CertOuterGeometry
import Dary.RootScaleBudget
import Dary.Terminal

namespace Dary.Root.Scale
open Profile

/-- The first scale at which the width is less than d times the chosen cutoff.
This covers both the normalized finite bands and the large-arity leading digit. -/
theorem exists_terminal_scale {d p j0 : Nat} (hd : 2≤d) (jpos : 0<j0) (jl : j0≤p) :
    ∃ h : Nat, j0≤p/d^h ∧ p/d^h<d*j0 :=
  Terminal.choose_scale d j0 p hd jpos jl

/-- Cancellation of the host-independent digit product in rounded zoom.
The same scalar lemma applies to the compact and unbounded payment margins. -/
theorem cancel_width_budget {u v lo hi E A budget rho : ℚ}
    (vpos : 0≤v) (e : 0≤E) (a : 0≤A) (r : 0≤rho) (b : 0<budget)
    (upper : u≤E*A*hi) (lower : A*lo≤E*v)
    (err : E^2≤budget) (margin : budget*hi≤rho*lo) :
    u≤rho*v := by
  apply (le_of_mul_le_mul_left (a:=budget) _ b)
  calc
    budget*u ≤ budget*(E*A*hi) := mul_le_mul_of_nonneg_left upper b.le
    _ = (E*A)*(budget*hi) := by ring1
    _ ≤ (E*A)*(rho*lo) := mul_le_mul_of_nonneg_left margin (mul_nonneg e a)
    _ = (E*rho)*(A*lo) := by ring1
    _ ≤ (E*rho)*(E*v) := mul_le_mul_of_nonneg_left lower (mul_nonneg e r)
    _ = E^2*(rho*v) := by ring1
    _ ≤ budget*(rho*v) := mul_le_mul_of_nonneg_right err (mul_nonneg r vpos)

end Dary.Root.Scale

namespace Dary.CertStarTilt
open Profile Root.Scale

theorem outer_size {d p s x : Nat} (hd : 12≤d) (hp : 3≤p)
    (near : (d-1)*p*x < (d-1)*(p+1)*(s+p)+x) (dense : d*(p+1)≤2*x) :
    5*p≤s ∧ 20*x≤33*s := by
  have tall:= under_floor hd hp near dense
  have h:=Nat.mul_le_mul_right p (show 10≤d-2 by omega)
  have five : 5*p≤s := by omega
  have A : 11≤d-1 := by omega
  have ap : 0<(d-1)*p := Nat.mul_pos (by omega) (by omega)
  have ratio : 8*x<11*(s+p) := by
    apply far_ratio (by decide) ap near
    have v:=Nat.mul_le_mul_left (d-1) hp
    have pred : (d-1)*p-1+1=(d-1)*p := by omega
    nlinarith only [v,pred,A]
  exact ⟨five,by omega⟩

/-- At arbitrary root width p, the ratio at the two movers differs by at
most 197/100 after cancellation of every lower-scale digit factor. -/
theorem outer_width {d K p s x : Nat} (hd : 12≤d) (hp : 3≤p)
    (prior : Root.EarlierColumns d (by omega) K) (hlt : p+1<K) (sx : s≤x)
    (near : (d-1)*p*x < (d-1)*(p+1)*(s+p)+x) (dense : d*(p+1)≤2*x) :
    let F:=evenCount d (by omega)
    widthRatio F p x ≤ (197/100:ℚ)*widthRatio F p s := by
  let hd' : 2≤d := by omega
  let F:=evenCount d hd'
  obtain ⟨h,lo,hi⟩:=exists_terminal_scale (show 2≤d by omega) (by decide : 0<1) (show 1≤p by omega)
  simp only [Nat.mul_one] at hi
  let j := p/d^h
  let S := s/d^h
  let X := ceilQ (d^h) x
  have scale : d^h=1 ∨ d≤d^h := by
    cases h with
    | zero => exact Or.inl (pow_zero d)
    | succ h => right; simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<d) (by omega : 1≤h+1))
  have fives := (outer_size hd hp near dense).1
  have Ps : 0<d^h := Nat.pow_pos (by omega)
  have hPJ : j*(d^h)≤p := Nat.div_mul_le_self _ _
  have support : j+1≤S := by
    apply (Nat.le_div_iff_mul_le Ps).mpr
    have m:=Nat.mul_le_mul_right (d^h) (show j+1≤5*j by dsimp only [j]; omega)
    nlinarith only [m,hPJ,fives]
  have Xs : S≤X := by
    dsimp [X,S,ceilQ]; have hm:=Nat.div_le_div_right (c:=d^h) sx; omega
  have left:=width_bounds (by omega : 3≤d) prior h p s hlt lo (by omega) support
  have right:=width_bounds (by omega : 3≤d) prior h p x hlt lo (by omega)
    (support.trans (Nat.div_le_div_right sx))
  have raw:=outer_terminal hd hp sx near dense scale lo hi
  have hS : (0:ℚ)<F j S := by exact_mod_cast (Carry.evenCount_positive_iff hd' j S).mpr (by omega)
  have hX : (0:ℚ)<F j X := by exact_mod_cast (Carry.evenCount_positive_iff hd' j X).mpr (by omega)
  have q : (100*10001:ℚ)*((F (j+1) X:ℚ)*(F j S:ℚ))≤
      (197*10000:ℚ)*((F j X:ℚ)*(F (j+1) S:ℚ)) := by exact_mod_cast raw
  have bound : (10001/10000:ℚ)*widthRatio F j X≤(197/100:ℚ)*widthRatio F j S := by
    unfold widthRatio
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hX hS]
    linarith only [q]
  exact cancel_width_budget (vpos:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((by have := perturb_one_le d h p; linarith) : 0≤perturb d h p)
    (digitProduct_pos (by omega) h p).le (by norm_num) (by norm_num)
    right.2 left.1 (outer_error hd lo rfl) bound

end Dary.CertStarTilt
