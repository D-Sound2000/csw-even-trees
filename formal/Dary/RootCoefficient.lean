import Dary.RootPaidSource

namespace Dary.Root.Telescope
open Carry

def prefactor (f : Nat → ℚ) (s y m t : Nat) :=
  f m*f s*f y/(f t*f (t+1))

def bracket (f g : Nat → ℚ) (s y m t : Nat) :=
  ratio f g m+ratio f g s+ratio f g y-ratio f g t-ratio f g (t+1)

theorem curvature_swap (f g : Nat → ℚ) (t : Nat) : mixedCurvature g f t=mixedCurvature f g t := by
  unfold mixedCurvature; ring1

/-- Four nonnegative scalar comparisons pay the product of one static slot
and the determinant. Treating both orientations separately retains all the
middle coefficients. The paid slot may already include a scalar multiplier. -/
theorem pays_slot (f g : Nat → ℚ) (s y m t : Nat) (l h : ℚ)
    (p0 : l≤prefactor f s y m t) (p1 : h≤prefactor f s y m t*bracket f g s y m t)
    (q0 : h≤prefactor g s y m t) (q1 : l≤prefactor g s y m t*bracket g f s y m t)
    (hK : 0≤curvature f t ∧ 0≤mixedCurvature f g t ∧ 0≤curvature g t) (b : Nat) :
    weightedQuad (rationalMarks [(l,h)]) b (quadAt f g t) ≤ term3 f g s y m t b := by
  have a := mul_le_mul_of_nonneg_right p0 hK.1
  have b' := mul_le_mul_of_nonneg_right p0 hK.2.1
  have c := mul_le_mul_of_nonneg_right p1 hK.1
  have e := mul_le_mul_of_nonneg_right q0 hK.2.2
  have g' := mul_le_mul_of_nonneg_right q0 hK.2.1
  have h' := mul_le_mul_of_nonneg_right q1 hK.2.2
  simp only [prefactor,bracket] at a b' c e g' h'
  rcases b with _|(_|(_|(_|b))) <;>
    simp [weightedQuad,rationalMarks,quadAt,term3,scalarTerm,mixedTerm,curvature_swap f g t] <;>
    linarith only [a,b',c,e,g',h']

theorem weighted_cons (r : ℚ×ℚ) (l : List (ℚ×ℚ)) (k : Degree → ℚ) (b : Nat) :
    weightedQuad (rationalMarks (r::l)) b k=
    applyRows [r] (fun j=>weightedQuad (rationalMarks l) j k) b := by
  rcases b with _|(_|(_|b)) <;> simp [applyRows,rationalMarks,weightedQuad] <;> ring1

theorem weighted_append (xs ys : List (ℚ×ℚ)) (k : Degree → ℚ) (b : Nat) :
    weightedQuad (rationalMarks (xs++ys)) b k=
      applyRows xs (fun j=>weightedQuad (rationalMarks ys) j k) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons r xs ih =>
    rw [List.cons_append,weighted_cons]
    cases b <;> simp [applyRows,ih]

/-- The reverse and forward telescope constants expressed without division
by intermediate increments. -/
theorem compact_constants {w rho A P Q B C : ℚ} (wp : 0<w) (rp : 1≤rho) (rt : rho≤2)
    (np : 0≤A) (forward : A≤P) (rev : A*w≤rho*Q)
    (bf : (2-rho)*w≤B) (br : 2-rho≤rho*w*C) :
    let delta := (2-rho)/4
    delta*A≤P ∧ delta*A*w≤P*B ∧ delta*A*w≤Q ∧ delta*A≤Q*C := by
  let delta := (2-rho)/4
  have dn : 0≤delta := by dsimp [delta]; linarith
  have dl : delta≤1 := by dsimp [delta]; linarith
  have ap := np.trans forward
  have rr : 0<rho := by linarith
  have bn : 0≤B := (mul_nonneg (by linarith) wp.le).trans bf
  have qn : 0≤Q := by
    apply nonneg_of_mul_nonneg_right (a:=rho)
    · exact (mul_nonneg np wp.le).trans rev
    · exact rr
  have cn : 0≤C := by
    apply nonneg_of_mul_nonneg_right (a:=rho*w)
    · exact (by linarith : (0:ℚ)≤2-rho).trans br
    · exact mul_pos rr wp
  have small : delta*rho^2≤2-rho := by
    have bb : rho^2≤4 := by nlinarith only [mul_nonneg (by linarith : 0≤2-rho) (by linarith : 0≤2+rho)]
    have z := mul_le_mul_of_nonneg_left bb dn
    dsimp [delta] at z ⊢
    linarith only [z]
  have sr : delta*rho≤1 := by
    dsimp [delta]
    nlinarith only [sq_nonneg (rho-1)]
  have core := mul_le_mul_of_nonneg_left dl np
  change delta*A≤P ∧ delta*A*w≤P*B ∧ delta*A*w≤Q ∧ delta*A≤Q*C
  constructor
  · linarith only [core,forward]
  constructor
  · have w1 := mul_le_mul_of_nonneg_left bf np
    have w2 := mul_le_mul_of_nonneg_right forward bn
    have w3 := mul_le_mul_of_nonneg_right (show delta≤2-rho by dsimp [delta]; linarith) (mul_nonneg np wp.le)
    linarith only [w1,w2,w3]
  constructor
  · have t := mul_le_mul_of_nonneg_left rev dn
    have t' := mul_le_mul_of_nonneg_right sr qn
    linarith only [t,t']
  · have t := mul_le_mul_of_nonneg_right small np
    have t' := mul_le_mul_of_nonneg_left br np
    have t'' := mul_le_mul_of_nonneg_right rev (mul_nonneg rr.le cn)
    apply le_of_mul_le_mul_left (a:=rho^2)
    · linarith only [t,t',t'']
    · positivity

end Dary.Root.Telescope
