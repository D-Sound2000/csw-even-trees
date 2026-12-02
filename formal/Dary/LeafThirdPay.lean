import Dary.LeafThirdProfile

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

structure Quad where
  c : ℚ
  m : ℚ
  h : ℚ

def quad (x y : RRow) : Quad := ⟨x.1*y.1,x.1*y.2+x.2*y.1,x.2*y.2⟩
def applyQ (Q : Quad) (tail : List RRow) : Nat→ℚ
  | 0 => Q.c * rationalMarks tail 0
  | 1 => Q.c * rationalMarks tail 1 + Q.m * rationalMarks tail 0
  | b+2 => Q.c*rationalMarks tail (b+2)+Q.m*rationalMarks tail (b+1)+Q.h*rationalMarks tail b

theorem expand_two (x y : RRow) (tail : List RRow) (b : Nat) :
    rationalMarks (x::y::tail) b = applyQ (quad x y) tail b := by
  rcases b with _|(_|b) <;> simp [rationalMarks,applyQ,quad] <;> ring1

theorem apply_le {x y : Quad} {tail : List RRow} (ht : ∀ z ∈ tail, PositiveRow z)
    (h0 : x.c≤y.c) (h1 : x.m≤y.m) (h2 : x.h≤y.h) (b : Nat) :
    applyQ x tail b ≤ applyQ y tail b := by
  have hp := rationalMarks_nonneg tail ht
  rcases b with _ | (_ | b)
  · exact mul_le_mul_of_nonneg_right h0 (hp _)
  · exact add_le_add (mul_le_mul_of_nonneg_right h0 (hp _)) (mul_le_mul_of_nonneg_right h1 (hp _))
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h0 (hp _)) (mul_le_mul_of_nonneg_right h1 (hp _)))
      (mul_le_mul_of_nonneg_right h2 (hp _))

theorem apply_scale (u : ℚ) (z : Quad) (xs : List RRow) (b : Nat) :
    applyQ ⟨u*z.c,u*z.m,u*z.h⟩ xs b = u * applyQ z xs b := by
  rcases b with _ | (_|b) <;> simp [applyQ] <;> ring1

def gainFloor (a s : ℚ) : Quad := ⟨s^2/2,a*s^3/4,a^2*s^4/24⟩

/-- The quadratic brackets in the mixed and all-triple gain are nonnegative
throughout t≥s≥30. Translating by the lower boundary gives polynomials with
nonnegative coefficients. -/
private theorem brackets (s t : ℚ) (hs : 30≤s) (ht : s≤t) :
    s^3/4 ≤ t*s*(s-1) + s*t*(t-1) - (5/4)*s*(s-1)*(t+2) - (s^3-s)/3 ∧
    s^4/24 ≤ s*(s-1)*t*(t-1) - (5/6)*(s^3-s)*(t+2) := by
  let u := s-30
  let v := t-s
  have hu : 0≤u := sub_nonneg.mpr hs
  have hv : 0≤v := sub_nonneg.mpr ht
  show _
  rw [show t=(u+30)+v by dsimp [u,v]; ring1,show s=u+30 by dsimp [u];ring1]
  constructor <;> apply sub_nonneg.mp
  · calc
      0 ≤ 1660 + 3105/2 * v^1 + 30 * v^2 + 1547/6 * u^1 + 417/4 * u^1 * v^1 + 1 * u^1 * v^2 + 47/4 * u^2 + 7/4 * u^2 * v^1 + 1/6 * u^3 := by positivity
      _ = _ := by ring1
  · calc
      0 ≤ 3950 + 28855 * v^1 + 870 * v^2 + 11135/3 * u^1 + 17831/6 * u^1 * v^1 + 59 * u^1 * v^2 + 2081/6 * u^2 + 102 * u^2 * v^1 + 1 * u^2 * v^2 + 34/3 * u^3 + 7/6 * u^3 * v^1 + 1/8 * u^4 := by positivity
      _ = _ := by ring1

theorem local_gain_param {d : Nat} (hd : 3≤d) {s t : Nat} (hs : 2≤s) (ht : s≤t)
    (c m h : ℚ) (hc : beta d≤c*alpha d)
    (lower : let S:ℚ:=s; let T:ℚ:=t
             m*S^3 ≤ T*S*(S-1)+S*T*(T-1)-(c/2)*S*(S-1)*(T+2)-(S^3-S)/3 ∧
             h*S^4 ≤ S*(S-1)*T*(T-1)-(c/3)*(S^3-S)*(T+2)) :
    let hd2 : 2≤d := by omega
    let D := quad (deriv d hd2 s) (deriv d hd2 t)
    let M := quad (state d hd2 s) (accel d hd2 t)
    (s:ℚ)^2/2≤D.c-M.c ∧ m*alpha d*(s:ℚ)^3≤D.m-M.m ∧ h*(alpha d)^2*(s:ℚ)^4≤D.h-M.h := by
  let A := alpha d
  let S : ℚ := s
  let T : ℚ := t
  let C := tripleB d (show 2≤d by omega) s
  let X := tripleU d (show 2≤d by omega) s
  let Y := tripleU d (show 2≤d by omega) t
  let W := tripleW d (show 2≤d by omega) t
  let B : ℚ := s.choose 2
  have hB : 2*B=S*(S-1) := cast_choose_pair s
  have hpA : 0≤A := (alpha_pos (by omega : 3≤d)).le
  have hS : 2≤S := by dsimp [S]; exact_mod_cast hs
  have hT : S≤T := by dsimp [S,T]; exact_mod_cast ht
  have hC : 0≤C := by dsimp [C,tripleB]; positivity
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hBup : C≤A*(S^3-S)/3 := tripleB_upper (by omega) _
  have hX : A*S*(S-1)≤X := (tripleU_bounds (d:=d) (by omega) s).1
  have hY : A*T*(T-1)≤Y := (tripleU_bounds (d:=d) (by omega) t).1
  have hpW : W ≤ c*A*(T+2) := (tripleW_upper (d:=d) (by omega) t).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  have h0 : S^2/2 ≤ S*T-B := by nlinarith only [hB,mul_nonneg (show 0≤S by linarith) (sub_nonneg.mpr hT),hS]
  have h1 := mul_le_mul_of_nonneg_left hY (show 0≤S by linarith)
  have h2 := mul_le_mul_of_nonneg_left hX (show 0≤T by linarith)
  have h3 := mul_le_mul_of_nonneg_left hpW hB0
  have hbEq : B=S*(S-1)/2 := by linarith
  rw [hbEq] at h3
  have br := lower
  have mixed := mul_le_mul_of_nonneg_left br.1 hpA
  have hmix : m*A*S^3 ≤ S*Y+X*T-(B*W+C) := by
    rw [hbEq]
    nlinarith only [mixed,h1,h2,h3,hBup]
  have h4 := mul_le_mul hX hY (mul_nonneg (mul_nonneg hpA (by linarith)) (by linarith))
    (show 0≤X by dsimp [X,tripleU]; positivity)
  have h5 := mul_le_mul hBup hpW (tripleW_nonnegative _ _) (hC.trans hBup)
  have high := mul_le_mul_of_nonneg_left br.2 (sq_nonneg A)
  have hhigh : h*A^2*S^4 ≤ X*Y-C*W := by nlinarith only [h4,h5,high]
  dsimp only [quad,deriv,accel,state,castRow,natRow,gainFloor]
  rw [evenCount_pair]
  simpa only [mul_one] using ⟨h0,hmix,hhigh⟩

theorem local_gain {d : Nat} (hd : 4≤d) {s t : Nat} (hs : 30≤s) (ht : s≤t) :
    let hd2 : 2≤d := by omega
    let D := quad (deriv d hd2 s) (deriv d hd2 t)
    let M := quad (state d hd2 s) (accel d hd2 t)
    let G := gainFloor (alpha d) s
    G.c ≤ D.c-M.c ∧ G.m ≤ D.m-M.m ∧ G.h ≤ D.h-M.h := by
  have br := brackets (s:ℚ) (t:ℚ) (by exact_mod_cast hs) (by exact_mod_cast ht)
  have checked := local_gain_param (d:=d) (by omega) (by omega : 2≤s) ht (5/2) (1/4) (1/24)
    (ratio_bound hd) (by dsimp only; constructor <;> linarith only [br.1,br.2])
  dsimp only [gainFloor]
  exact ⟨checked.1,by linarith only [checked.2.1],by linarith only [checked.2.2]⟩

end Dary.Root.Triple
