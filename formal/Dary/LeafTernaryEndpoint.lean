import Dary.RootAmplifiedTransfer
import Dary.RootGeometry
import Dary.CertThird

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.Root.Telescope

def top (p s : Nat) := (2*(p+1)*(s+p)-1)/(2*p-1)

theorem top_mono (p : Nat) {s t : Nat} (st : s≤t) : top p s≤top p t :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right st p)) _)

def massValues (f₀ g₀ f₁ g₁ f₂ f₃ : Nat) : Prop :=
  let den := f₁*g₀
  let num := g₁*f₀
  4*f₂*f₃*den+num*f₀^2≤2*den*f₀^2

instance (a b c d e f : Nat) : Decidable (massValues a b c d e f) := Nat.decLe _ _

def massAt (F : Nat→Nat→Nat) (p a z : Nat) : Prop :=
  massValues (F p a) (F (p+1) a) (F p z) (F (p+1) z) (F p (z-2)) (F p ((z+1)/3))

/-- A certified rectangle checks the worst spread and the two largest
capacities in the inner product. Monotonicity then includes every host in it. -/
theorem transfer_mass {k s x a z : Nat} (prior : EarlierColumns 3 (by decide) k)
    (pk : 0<k/3) (next : k/3+1<k) (support : k/3+1≤a) (aS : a≤s) (xz : x≤z)
    (gap : s+2≤x) (cap : (z+1)/3≤a) (mid : List Nat) (len : mid.length+2=3)
    (range : ∀u∈mid,s≤u ∧ u≤x)
    (check : massAt (evenCount 3 (by decide)) (k/3) a z) :
    partitionScore 3 (by decide) k (s::x::mid) ≤ partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  let F:=evenCount 3 (by decide)
  let p:=k/3
  let f:=fun n=>(F p n:ℚ)
  let g:=fun n=>(F (p+1) n:ℚ)
  let den:=f z*g a
  let num:=g z*f a
  let rho:=num/den
  have fs : 0<f a := by dsimp only [f,F,p]; exact_mod_cast (evenCount_positive_iff (by decide : 2≤3) _ _).2 (by omega)
  have gs : 0<g a := by dsimp only [g,F,p]; exact_mod_cast (evenCount_positive_iff (by decide : 2≤3) _ _).2 (by omega)
  have fz : 0<f z := by dsimp only [f,F,p]; exact_mod_cast (evenCount_positive_iff (by decide : 2≤3) _ _).2 (by omega)
  have denpos : 0<den := mul_pos fz gs
  have rhopos : 0≤rho := div_nonneg (mul_nonneg (Nat.cast_nonneg _) fs.le) denpos.le
  have hcross : 4*f (z-2)*f ((z+1)/3)*den+num*(f a)^2≤2*den*(f a)^2 := by
    dsimp only [f,g,num,den,F,p]
    exact_mod_cast check
  have first : 0≤4*f (z-2)*f ((z+1)/3)*den := by
    apply mul_nonneg _ denpos.le
    dsimp only [f];positivity
  have hnum : num≤2*den := by
    apply le_of_mul_le_mul_right (a:=(f a)^2) _ (sq_pos_of_pos fs)
    linarith only [hcross,first]
  have r2 : rho≤2 := (div_le_iff₀ denpos).2 hnum
  have cap' {t h : Nat} (ts : t<x-1) (hh : h∈staticCap 3 (t+1)) : h≤(z+1)/3 := by
    have ha := Geometry.static_cap_ceiling (d:=3) (by decide) hh
    unfold Scale.ceilQ at ha
    split at ha <;> omega
  have middle : ∀ u∈mid,s≤u ∧ u≤x-1+1 := by simpa only [show x-1+1=x by omega] using range
  rw [←show x-1+1=x by omega]
  have step := source_mass_transfer (d:=3) (k:=k) (s:=s) (y:=x-1) (by decide) prior mid len middle
    (by omega) pk next (by omega) rho r2
  rw [show x-1+1=x by omega] at step ⊢
  apply step
  · have left := TP.ratios_ordered (d:=3) (by decide) prior next (by omega : k/3≤x) xz
    have right := TP.ratios_ordered (d:=3) (by decide) prior next (by omega : k/3≤a) aS
    change g x/f x ≤ rho*(g s/f s)
    calc
      _ ≤ g z/f z := left
      _ = rho*(g a/f a) := by dsimp only [rho,num,den];field_simp [fs.ne',gs.ne',fz.ne'];ring1
      _ ≤ _ := mul_le_mul_of_nonneg_left right rhopos
  · intro t _ tx u hu
    exact (cap' tx hu).trans (cap.trans aS)
  · dsimp only
    intro t _ tx
    obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp (static_length (d:=3) (by decide) (t+1))
    have capu := cap' tx (show u ∈ staticCap 3 (t+1) by rw [hu]; simp)
    have mono (v w : Nat) (vw : v≤w) : f v≤f w := by
      dsimp only [f,F];exact_mod_cast evenCount_mono (d:=3) (by decide) p vw
    have prod := mul_le_mul (mono t (z-2) (by omega)) (mono u ((z+1)/3) capu)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have budget : 4*f (z-2)*f ((z+1)/3) ≤ (2-rho)*(f a)^2 := by
      apply le_of_mul_le_mul_right (a:=den) _ denpos
      have eq : rho*den=num := div_mul_cancel₀ num denpos.ne'
      calc
        _ ≤ 2*den*(f a)^2-num*(f a)^2 := by linarith only [hcross]
        _ = _ := by rw [←eq];ring1
    have larger := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ fs.le (mono _ _ aS) 2) (sub_nonneg.mpr r2)
    change 4*f t*Dense.product f (staticCap 3 (t+1)) ≤ (2-rho)*(f s)^2
    rw [hu]
    simp only [Dense.product,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,mul_one]
    nlinarith only [prod,budget,larger]

theorem transfer_patch {k s x : Nat} (mid : List Nat) (len : mid.length+2=3)
    (lower : ∀a∈mid,s≤a) (h : Dary.CertLow.patch (evenCount 3 (by decide)) 3 (k/3) s x (k%3)) :
    partitionScore 3 (by decide) k (s::x::mid) ≤ partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  let F:=evenCount 3 (by decide)
  let r:=Dary.CertLow.pair F (k/3)
  let D:=DirectLow.naturalDelta (r s) (r x) (r (s+1)) (r (x-1))
  obtain ⟨c,m,hg,pay⟩ := h
  have add : DirectLow.Adds (r s) (r x) (r (s+1)) (r (x-1)) D := DirectLow.adds_of_nonnegative _ _ _ _ c m hg
  have cross := DirectLow.two_factor_gain add (mid.map r) (k%3)
  have bound := DirectLow.minimum_le_gain D (r s) (mid.map r) (by
    intro z hz;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact ⟨evenCount_mono (d:=3) (by decide) _ (lower _ hu),evenCount_mono (d:=3) (by decide) _ (lower _ hu)⟩) (k%3)
  have kk : 3*(k/3)+k%3=k := by omega
  change F (3*(k/3)+k%3) s+F _ x≤F _ (s+1)+F _ (x-1)+DirectLow.minimumGain D (3-2) (r s) (k%3) at pay
  rw [kk] at pay
  rw [List.length_map,show mid.length=3-2 by omega] at bound
  change _+marks ((s::x::mid).map r) _ ≤ _+marks (((s+1)::(x-1)::mid).map r) _
  simp only [List.map_cons,List.sum_cons]
  dsimp only [F] at pay
  omega

end Dary.Root.TernaryEndpoint
