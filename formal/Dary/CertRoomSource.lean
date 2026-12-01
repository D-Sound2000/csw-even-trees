import Dary.CertLowRoom
import Dary.CertOuterGeometry
import Dary.RootGeometry
import Dary.CarryProductBudget
import Dary.RootMultiscale

namespace Dary.CertLow.Room
open Profile Carry Root.Scale

/-- No rounding of a middle capacity can exceed the ceiling of the largest
endpoint in its interval. -/
theorem cap_le {d B t a : Nat} (hd : 2≤d) (tb : t≤B) (ha : a∈staticCap d t) :
    a≤(B+d-1)/d := by
  apply (Root.Geometry.static_cap_ceiling hd ha).trans
  apply (ceilQ_le_iff (by omega)).mpr
  have e:=Nat.mod_add_div (B+d-1) d
  have r:=Nat.mod_lt (B+d-1) (by omega : 0<d)
  omega

/-- Below the far cutoff every actual unchanged local capacity lies below
the moving minimum. This remains valid at p=s and the first admissible d. -/
theorem local_caps {d p s x : Nat} (hd : 4≤d) (hp : 3≤p) (ps : p≤s)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x)
    {t a : Nat} (tx : t≤x) (am : a∈staticCap d t) : a≤s := by
  let A:=d-1
  have a3 : 3≤A := by dsimp [A]; omega
  have ap : 0<A*p := Nat.mul_pos (by omega) (by omega)
  have ratio : 2*x<3*(s+p) := by
    apply CertStarTilt.far_ratio (by decide) ap near
    have h:=Nat.mul_le_mul_left A hp
    have e : A*p-1+1=A*p := by omega
    nlinarith only [h,e,a3]
  have ds := Nat.mul_le_mul_right s hd
  exact (Root.Geometry.static_cap_ceiling (by omega) am).trans ((ceilQ_le_iff (by omega)).mpr (by omega))

private theorem product_upper {f : Nat→ℚ} (xs : List Nat) (A : ℚ)
    (ap : 0≤A) (bounds : ∀u∈xs,0≤f u ∧ f u≤A) :
    Dense.product f xs≤A^xs.length := by
  induction xs with
  | nil => simp [Dense.product]
  | cons a xs ih =>
    have ha:=bounds a (by simp)
    have tail:=ih (fun u hu=>bounds u (by simp [hu]))
    rw [List.length_cons,pow_succ']
    exact (mul_le_mul_of_nonneg_left tail ha.1).trans (mul_le_mul_of_nonneg_right ha.2 (pow_nonneg ap _))

/-- Every stronger archived corner gives the same source mass criterion,
including any number of unequal middle branches and every target residue. -/
theorem mass_of_strong {d K p l B s x : Nat} (hd : 4≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hlt : p+1<K) (_pl : p≤l) (ls : l≤s) (sx : s+2≤x) (xB : x≤B)
    (cert : strong (evenCount d (by omega)) d p l B) :
    let F:=evenCount d (by omega)
    let f:=fun u=>(F p u:ℚ)
    p+1≤s ∧ ∃rho : ℚ, rho≤2 ∧ widthRatio F p x≤rho*widthRatio F p s ∧
    (x<d*p ∨ ∀t,s≤t → t+2≤x →
      4*f t*Dense.product f (staticCap d (t+1))≤(2-rho)*f s^(d-1)) := by
  let F:=evenCount d (by omega)
  let f:=fun u=>(F p u:ℚ)
  let g:=fun u=>(F (p+1) u:ℚ)
  let den:=F (p+1) l*F p B
  let num:=F (p+1) B*F p l
  let a:=(B+d-1)/d
  let rho:=(num:ℚ)/(den:ℚ)
  rcases cert with ⟨gL,guard,cases⟩
  change 0<F (p+1) l at gL
  change num≤2*den at guard
  have small := (evenCount_positive_iff (by omega : 2≤d) (p+1) l).mp gL
  have nz (u) (lu : l≤u) : (0:ℚ)<f u := by
    dsimp only [f,F]
    exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) p u).mpr (by omega)
  have denP : 0<den := Nat.mul_pos gL ((evenCount_positive_iff (by omega : 2≤d) p B).mpr (by omega))
  have dq : (0:ℚ)<den := by exact_mod_cast denP
  have dp : (den:ℚ)=g l*f B := by simp only [den,Nat.cast_mul,g,f]
  have np : (num:ℚ)=g B*f l := by simp only [num,Nat.cast_mul,g,f]
  have upper : rho≤2 := (div_le_iff₀ dq).mpr (by exact_mod_cast guard)
  have ord (u v) (uv : u≤v) : g u*f v≤g v*f u := by
    dsimp only [g,f,F]
    exact_mod_cast Root.Scale.source_order (by omega : 3≤d) prior hlt u v uv
  have lB : l≤B := by omega
  have rq : rho*(g l/f l)=g B/f B := by
    dsimp only [rho]
    rw [dp,np]
    have gl : 0<g l := by dsimp only [g]; exact_mod_cast gL
    field_simp [gl.ne',(nz l le_rfl).ne',(nz B lB).ne']; ring1
  have zs : 0≤rho := div_nonneg (Nat.cast_nonneg _) dq.le
  have rs : g l/f l≤g s/f s := (div_le_div_iff₀ (nz l le_rfl) (nz s ls)).mpr (ord _ _ ls)
  have rx : g x/f x≤g B/f B := (div_le_div_iff₀ (nz x (by omega)) (nz B lB)).mpr (ord _ _ xB)
  refine ⟨by omega,rho,upper,rx.trans (rq ▸ mul_le_mul_of_nonneg_left rs zs),?_⟩
  rcases cases with free|pay
  · exact Or.inl (by omega)
  right
  change 4*den*F p a^(d-2)*F p (B-2)≤(2*den-num)*F p l^(d-1) at pay
  have qq : 4*(den:ℚ)*f a^(d-2)*f (B-2)≤(2*(den:ℚ)-(num:ℚ))*f l^(d-1) := by
    have q := Nat.cast_le (α:=ℚ).mpr pay
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub guard,Nat.cast_ofNat,f] using q
  have margin : 4*f a^(d-2)*f (B-2) ≤ (2-rho)*f l^(d-1) := by
    apply le_of_mul_le_mul_left (a:=(den:ℚ)) _ dq
    have id : (den:ℚ)*(2-rho)=2*(den:ℚ)-(num:ℚ) := by dsimp [rho]; field_simp
    rw [←mul_assoc (den:ℚ) (2-rho),id]
    linarith only [qq]
  intro t st tx
  have mono {u v : Nat} (uv : u≤v) : f u≤f v := by dsimp only [f,F]; exact_mod_cast evenCount_mono (by omega : 2≤d) p uv
  have here:=product_upper (f:=f) (staticCap d (t+1)) (f a) (Nat.cast_nonneg _)
    (fun u hu=>⟨Nat.cast_nonneg _,mono (cap_le (by omega) (by omega : t+1≤B) hu)⟩)
  rw [static_length (by omega)] at here
  have tt:=mono (show t≤B-2 by omega)
  have localCost := mul_le_mul_of_nonneg_left
    (mul_le_mul tt here (Dense.product_nonneg f (fun _=>Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) (by decide : (0:ℚ)≤4)
  have admitted := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (mono ls) (d-1))
    (show 0≤2-rho by linarith)
  linarith only [localCost,margin,admitted]

end Dary.CertLow.Room
