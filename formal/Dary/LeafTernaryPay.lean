import Dary.LeafThirdCurvature

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def ternaryFloor (a s : ℚ) : Quad := ⟨s^2/2,(3/10)*a*s^3,(12/125)*a^2*s^4⟩

/-- At s≥256 the coefficientwise comparison can use a single static slot.
The translated polynomials below are exact expansions at s=256,t=s. -/
private theorem expanded (s t : ℚ) (hs : 256≤s) (ht : s≤t) :
    (3/10)*s^3≤t*s*(s-1)+s*t*(t-1)-(4/3)*s*(s-1)*(t+2)-(s^3-s)/3 ∧
    (12/125)*s^4≤s*(s-1)*t*(t-1)-(8/9)*(s^3-s)*(t+2) := by
  let u:=s-256
  let v:=t-s
  have hu : 0≤u := sub_nonneg.mpr hs
  have hv : 0≤v := sub_nonneg.mpr ht
  rw [show t=(u+256)+v by dsimp [u,v]; ring1,show s=u+256 by dsimp [u];ring1]
  constructor <;> apply sub_nonneg.mp
  · calc
      0 ≤ 1707776/5 + 109056 * v^1 + 256 * v^2 + 72749/15 * u^1 + 2558/3 * u^1 * v^1 + 1 * u^1 * v^2 + 334/15 * u^2 + 5/3 * u^2 * v^1 + 1/30 * u^3 := by positivity
      _ = _ := by ring1
  · calc
      0 ≤ 205672448/125 + 55335680/3 * v^1 + 65280 * v^2 + 34039632/125 * u^1 + 1952273/9 * u^1 * v^1 + 511 * u^1 * v^2 + 3422797/1125 * u^2 + 2551/3 * u^2 * v^1 + 1 * u^2 * v^2 + 1462/125 * u^3 + 10/9 * u^3 * v^1 + 17/1125 * u^4 := by positivity
      _ = _ := by ring1

theorem local_gain_ternary {s t : Nat} (hs : 256≤s) (ht : s≤t) :
    let D:=quad (deriv 3 (by decide) s) (deriv 3 (by decide) t)
    let M:=quad (state 3 (by decide) s) (accel 3 (by decide) t)
    let G:=ternaryFloor (alpha 3) s
    G.c≤D.c-M.c ∧ G.m≤D.m-M.m ∧ G.h≤D.h-M.h := by
  have b := expanded (s:ℚ) (t:ℚ) (by exact_mod_cast hs) (by exact_mod_cast ht)
  exact local_gain_param (d:=3) (by decide) (by omega : 2≤s) ht (8/3) (3/10) (12/125)
    (ratio_ternary_or_more (by decide)) (by dsimp only; constructor <;> linarith only [b.1,b.2])

end Dary.Root.Triple
