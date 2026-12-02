import Dary.CarryNonstar
import Dary.RootZoom

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial

def coeff (xs : List Row) := signedMarks (xs.map fun (z:Row) => ((z.1:ℚ),(z.2:ℚ)))

theorem coeff_nat (xs : List Row) (j : ℕ) : coeff xs j = (marks xs j:ℚ) :=
  (signedMarks_nat _ _).trans (rationalMarks_nat xs j)

theorem coeff_pos (xs : List Row) (j : ℤ) : 0≤coeff xs j :=
  signedMarks_nonneg _ (by intro z hz; obtain ⟨v,_,rfl⟩:=List.mem_map.mp hz;
                           exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩) j

theorem coeff_lc (xs : List Row) : coefLC (coeff xs) :=
  signedMarks_lc _ (by intro z hz; obtain ⟨v,_,rfl⟩:=List.mem_map.mp hz;
                       exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩)

theorem coeff_cons (x : Row) (xs : List Row) (j : ℤ) :
    coeff (x::xs) j=x.1*coeff xs j+x.2*coeff xs (j-1) := rfl

theorem coeff_perm {xs ys : List Row} (h : xs.Perm ys) : coeff xs=coeff ys :=
  funext fun j=>signedMarks_perm (h.map _) j

/-- Inclusion probability for a prescribed row when degree j is fixed. -/
def marginal (total : ℤ→ℚ) (z : Row×List Row) (j : ℤ) :=
  (z.1.2:ℚ)*coeff z.2 (j-1)/total j

theorem marginal_mono (x : Row) (xs : List Row) (j : ℤ)
    (pos₀ : 0<coeff (x::xs) j) (pos₁ : 0<coeff (x::xs) (j+1)) :
    marginal (coeff (x::xs)) (x,xs) j ≤ marginal (coeff (x::xs)) (x,xs) (j+1) := by
  unfold marginal
  apply (div_le_div_iff₀ pos₀ pos₁).mpr
  simp only [coeff_cons,add_sub_cancel_right]
  have h := (coeff_lc xs) j j le_rfl
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg x.1) (Nat.cast_nonneg x.2):0≤(x.1:ℚ)*x.2)]

/-- The probability of selecting both displayed positions is monotone with
the total degree, including the endpoint degrees. -/
theorem two_selected (x y : Row) (xs : List Row) (j : ℤ)
    (pos₀ : 0<coeff (x::y::xs) j) (pos₁ : 0<coeff (x::y::xs) (j+1)) :
    coeff xs (j-2)/coeff (x::y::xs) j ≤ coeff xs (j-1)/coeff (x::y::xs) (j+1) := by
  apply (div_le_div_iff₀ pos₀ pos₁).mpr
  simp only [coeff_cons,add_sub_cancel_right]
  rw [show j-2=j-1-1 by omega]
  have h := (coeff_lc xs) (j-1) j (by omega)
  have g := (coeff_lc xs) (j-1) (j-1) le_rfl
  rw [sub_add_cancel] at g
  have h₀ := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg x.1) (Nat.cast_nonneg y.1):0≤(x.1:ℚ)*y.1)
  have h₁ := mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg x.2) (Nat.cast_nonneg y.1):0≤(x.2:ℚ)*y.1)
  have h₂ := mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg x.1) (Nat.cast_nonneg y.2):0≤(x.1:ℚ)*y.2)
  linarith only [h₀,h₁,h₂]

/-- Compare marginal increments for two rows. A larger success odds can
increase the increment by at most the same odds ratio. -/
theorem compare_marginals (x y : Row) (xs : List Row) (j : ℤ)
    (pos₀ : 0<coeff (x::y::xs) j) (pos₁ : 0<coeff (x::y::xs) (j+1))
    (ordered : x.2*y.1≤x.1*y.2) :
    let T:=coeff (x::y::xs)
    let px:=marginal T (x,y::xs)
    let py:=marginal T (y,x::xs)
    (x.2:ℚ)*y.1*(py (j+1)-py j) ≤ (x.1:ℚ)*y.2*(px (j+1)-px j) := by
  let T:=coeff (x::y::xs)
  let px:=marginal T (x,y::xs)
  let py:=marginal T (y,x::xs)
  let h : ℚ := (x.2:ℚ)*y.2*((x.1:ℚ)*y.2-x.2*y.1)
  have eq (i : ℤ) : (x.1:ℚ)*y.2*px i-(x.2:ℚ)*y.1*py i =
      h*(coeff xs (i-2)/T i) := by
    simp only [px,py,marginal,coeff_cons,h]
    rw [show i-2=i-1-1 by omega]
    ring1
  have hn : 0≤h := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (by exact_mod_cast ordered))
  have h₂ := mul_le_mul_of_nonneg_left (two_selected x y xs j pos₀ pos₁) hn
  change h*(coeff xs (j-2)/T j) ≤ h*(coeff xs (j-1)/T (j+1)) at h₂
  have f := eq (j+1)
  rw [show j+1-2=j-1 by omega] at f
  rw [←f,←eq] at h₂
  change (x.2:ℚ)*y.1*(py (j+1)-py j) ≤ (x.1:ℚ)*y.2*(px (j+1)-px j)
  linarith only [h₂]

end Dary.Carry.TP
