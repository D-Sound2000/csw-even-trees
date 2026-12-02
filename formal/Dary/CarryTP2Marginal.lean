import Dary.CarryTP2Gap

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial

theorem map_sum_rat {α : Type*} (xs : List α) (f : α→ℕ) :
    ((xs.map f).sum:ℚ) = (xs.map fun t=>(f t:ℚ)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sum_smul_rat {α : Type*} (xs : List α) (f : α→ℚ) (w : ℚ) :
    (xs.map fun t=>w*f t).sum=w*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem marginal_total (xs : List Row) (j : ℕ) (pos : 0<coeff xs j) :
    ((point xs).map (fun z=>marginal (coeff xs) z j)).sum = (j:ℚ) := by
  cases j with
  | zero =>
    have zero (z : Row × List Row) : marginal (coeff xs) z (0:ℤ)=0 := by
      unfold marginal
      rw [show (0:ℤ)-1=-1 by decide]
      have h : coeff z.2 (-1)=0 := signedMarks_neg _ (by decide)
      rw [h,mul_zero,zero_div]
    simp [zero]
    induction (point xs).length with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  | succ j =>
    have h := congrArg (fun n : ℕ => (n:ℚ)) (Root.Zoom.high_mass xs j)
    simp only [Root.Zoom.mass,map_sum_rat,Nat.cast_mul,Nat.cast_succ] at h
    have term (z : Row × List Row) : marginal (coeff xs) z ((j+1:ℕ):ℤ) =
        (coeff xs (j+1:ℕ))⁻¹ * ((z.1.2:ℚ)*marks z.2 j) := by
      simp only [marginal,Nat.cast_succ,add_sub_cancel_right,coeff_nat]
      ring1
    simp only [term,sum_smul_rat]
    rw [h,←coeff_nat]
    change _=_
    have pos' : 0<coeff xs ((j:ℤ)+1) := by simpa only [Nat.cast_succ] using pos
    field_simp [pos'.ne']

theorem point_delta_le (x : Row) (xs : List Row) (j : ℤ) (rho : ℚ)
    (rho1 : 1≤rho) (hx : 0<x.2) (hy : ∀ y∈xs,0<y.1)
    (ord : ∀ y∈xs,x.2*y.1≤x.1*y.2)
    (bounds : ∀ y∈xs,(x.1:ℚ)*y.2≤rho*(x.2*y.1))
    (pos₀ : 0<coeff (x::xs) j) (pos₁ : 0<coeff (x::xs) (j+1))
    (z : Row×List Row) (hz : z∈point (x::xs)) :
    let T:=coeff (x::xs)
    let P:=marginal T (x,xs)
    marginal T z (j+1)-marginal T z j ≤ rho*(P (j+1)-P j) := by
  let T:=coeff (x::xs)
  let P:=marginal T (x,xs)
  have mono := sub_nonneg.mpr (marginal_mono x xs j pos₀ pos₁)
  rcases List.mem_cons.mp hz with h|h
  · subst z
    simpa using mul_le_mul_of_nonneg_right rho1 mono
  · obtain ⟨⟨y,ys⟩,hy',rfl⟩ := List.mem_map.mp h
    have perm : xs.Perm (y::ys) := reinsert hy'
    have mem : y∈xs := perm.mem_iff.mpr (by simp)
    have eq := coeff_perm perm
    have eq' := coeff_perm (List.Perm.cons x perm)
    have cp := compare_marginals x y ys j (eq' ▸ pos₀) (eq' ▸ pos₁) (ord y mem)
    dsimp only at cp ⊢
    rw [←eq'] at cp
    simp only [marginal,←eq] at cp
    have denom : (0:ℚ)<x.2*y.1 := mul_pos (by exact_mod_cast hx) (by exact_mod_cast hy y mem)
    have upper := mul_le_mul_of_nonneg_right (bounds y mem) mono
    apply le_of_mul_le_mul_left _ denom
    dsimp only [marginal] at upper ⊢
    linarith only [upper,cp]

theorem sum_delta_bound {α : Type*} (xs : List α) (f g : α→ℚ) (b : ℚ)
    (h : ∀ x∈xs,g x-f x≤b) :
    (xs.map g).sum-(xs.map f).sum ≤ (xs.length:ℚ)*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    have tail := ih (fun t ht=>h t (List.mem_cons_of_mem x ht))
    linarith only [tail,h x (by simp)]

/-- Uniform mark gap at a minimum-odds slot. The proof only uses
the ordinary log concavity of a real-rooted product of linear factors,
as checked by direct induction in signedMarks_lc. -/
theorem minimum_gap (x : Row) (xs : List Row) (j : ℕ) (rho : ℚ)
    (rho1 : 1≤rho) (hx : 0<x.2) (hy : ∀ y∈xs,0<y.1)
    (ord : ∀ y∈xs,x.2*y.1≤x.1*y.2)
    (bounds : ∀ y∈xs,(x.1:ℚ)*y.2≤rho*(x.2*y.1))
    (pos₀ : 0<coeff (x::xs) j) (pos₁ : 0<coeff (x::xs) (j+1:ℕ)) :
    let T:=coeff (x::xs)
    let P:=marginal T (x,xs)
    1≤((xs.length:ℚ)+1)*rho*(P (j+1)-P j) := by
  let T:=coeff (x::xs)
  let P:=marginal T (x,xs)
  have one : 0<T ((j:ℤ)+1) := by exact_mod_cast pos₁
  have h := sum_delta_bound (point (x::xs)) (fun z=>marginal T z j)
    (fun z=>marginal T z (j+1)) (rho*(P (j+1)-P j))
    (point_delta_le x xs j rho rho1 hx hy ord bounds pos₀ one)
  have s := marginal_total (x::xs) j pos₀
  have t := marginal_total (x::xs) (j+1) pos₁
  have l := congrArg List.length (point_first (x::xs))
  simp only [List.length_map,List.length_cons] at l
  simp only [Nat.cast_succ] at t
  change _ = _ at s t
  dsimp only [T] at h
  rw [s,t,l,Nat.cast_succ] at h
  dsimp only [P,T] at h ⊢
  linarith only [h]

end Dary.Carry.TP
