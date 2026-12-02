import Dary.ProfileTable
import Mathlib.Tactic.Linarith

/-! Normalized finite certificate for all deeper target widths in arities
4 to 11. The cell alternatives use natural-number arithmetic throughout. -/
namespace Dary.Terminal
open Dary.Profile

def top (d j s : Nat) : Nat := ((d-1)*(d*j+1)*(s+j+2)-1)/((d-1)*(d*j)-1)

theorem top_mono {d j s t : Nat} (h : s ≤ t) : top d j s ≤ top d j t := by
  unfold top
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _)

def denseTest (d j x : Nat) : Bool := 2*(x+1) ≤ max d 6*j

def growthTest (F : Nat → Nat → Nat) (d j s x : Nat) : Bool :=
  let y := (d-1)*d*s
  1000000*y*F j (s+1)*F (j+1) x ≥
    1000001*(y+1)*F j s*F (j+1) (x+1)

def withinTest (d j x num den : Nat) : Bool := num ≤ 2*den && x+1 ≤ d*j

def amplificationTest (d j s x num den : Nat) : Bool :=
  let t := 1+(d-1)*(d*s-2*(x+1))
  let h := s+1
  let credit := 6*h^3 + 6*t*j*h^2 + 3*t*(t-1)*j^2*h + t*(t-1)*(t-2)*j^3
  num < 2*den && 2*(x+1) ≤ d*s && 24*den*h^3 ≤ credit*(2*den-num)

def cell (F : Nat → Nat → Nat) (d j s x : Nat) : Bool :=
  denseTest d j x || (j < s &&
    (growthTest F d j s x ||
      (let num := 1000001*F (j+1) (x+1)*F j s
       let den := 1000000*F j (x+1)*F (j+1) s
       withinTest d j x num den || amplificationTest d j s x num den)))

def row (F : Nat → Nat → Nat) (d j s : Nat) : Bool :=
  (List.range (top d j s + 1 - s)).all fun offset => cell F d j s (s+offset)

def block (d j first count : Nat) : Bool :=
  let T := buildRows d (j+1) (top d j (first+count)+2)
  (List.range count).all fun offset => row (readCell T) d j (first+offset)

theorem block_sound {d j first count : Nat} (hd : 2 ≤ d) (cert : block d j first count = true)
    {s x : Nat} (hs : first ≤ s) (hs' : s < first+count) (hx : s ≤ x) (hx' : x ≤ top d j s) :
    cell (evenCount d hd) d j s x = true := by
  let N := top d j (first+count)+2
  let T := buildRows d (j+1) N
  have atS := List.all_eq_true.mp cert (s-first) (List.mem_range.mpr (by omega))
  have hs0 : first+(s-first)=s := by omega
  change row (readCell T) d j (first+(s-first)) = true at atS
  rw [hs0] at atS
  have atX := List.all_eq_true.mp atS (x-s) (List.mem_range.mpr (by omega))
  have hx0 : s+(x-s)=x := by omega
  change cell (readCell T) d j s (s+(x-s)) = true at atX
  rw [hx0] at atX
  have ht := top_mono (d:=d) (j:=j) hs'.le
  have high : x+1<N := by dsimp [N]; omega
  have changeCell : ∀ v n, v≤j+1 → n < N → readCell T v n = evenCount d hd v n :=
    buildRows_correct d hd (j+1) N
  simpa only [cell, growthTest, changeCell j s (by omega) (by omega), changeCell (j+1) s (by omega) (by omega),
    changeCell j (s+1) (by omega) (by omega), changeCell (j+1) (x+1) (by omega) high,
    changeCell j (x+1) (by omega) high, changeCell (j+1) x (by omega) (by omega)] using atX

/-- There is a finite terminal band of target digits independent of depth. -/
theorem choose_scale (d L p : Nat) (hd : 2 ≤ d) (hL : 0 < L) (hp : L ≤ p) :
    ∃ h : Nat, L ≤ p/(d^h) ∧ p/(d^h) < d*L := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases small : p<d*L
    · exact ⟨0, by simpa using hp, by simpa using small⟩
    have pos : 0 < d := by omega
    have sub : p/d < p := Nat.div_lt_self (by omega) (by omega)
    have low : L ≤ p/d := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using Nat.le_of_not_gt small)
    obtain ⟨h,lo,hi⟩ := ih (p/d) sub low
    refine ⟨h+1, ?_, ?_⟩
    · simpa [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm] using lo
    · simpa [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm] using hi

end Dary.Terminal
