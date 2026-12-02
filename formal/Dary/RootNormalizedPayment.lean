import Dary.RootCompactRoom
import Dary.RootGeometry
import Dary.CarryProductBudget

namespace Dary.Root.Telescope
open Carry Profile

def lightMass (xs : List (ℚ×ℚ)) := (xs.map Prod.fst).foldr (· * ·) 1

def unitMarks (n : Nat) (w : ℚ) := rationalMarks (List.replicate n (1,w))

private theorem unit_nonneg (n : Nat) {w : ℚ} (hw : 0≤w) (b : Nat) :
    0≤unitMarks n w b := by
  apply rationalMarks_nonneg
  intro r hr
  rw [(List.mem_replicate.mp hr).2]
  exact ⟨zero_le_one,hw⟩

theorem lightMass_nonneg (xs : List (ℚ×ℚ)) (h : ∀ r∈xs,0≤r.1) : 0≤lightMass xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons r xs ih => exact mul_nonneg (h _ (by simp)) (ih (fun x hx=>h x (by simp [hx])))

private theorem unit_cons (z : ℚ×ℚ) (xs : List (ℚ×ℚ)) (w : ℚ) (b : Nat) :
    lightMass (z::xs)*unitMarks (z::xs).length w b =
    applyRows [(z.1,z.1*w)] (fun j=>lightMass xs*unitMarks xs.length w j) b := by
  cases b <;> simp [lightMass,unitMarks,List.replicate_succ,rationalMarks,applyRows] <;> ring1

theorem weighted_upper (xs : List (ℚ×ℚ)) {w : ℚ} (hw : 0≤w)
    (h : ∀ z∈xs,0≤z.1 ∧ 0≤z.2 ∧ z.2≤z.1*w) (b : Nat) :
    rationalMarks xs b ≤ lightMass xs*unitMarks xs.length w b := by
  induction xs generalizing b with
  | nil => simp [lightMass,unitMarks]
  | cons z xs ih =>
    have ⟨l,g,bound⟩ := h z (by simp)
    have sub := ih (fun a ha=>h a (by simp [ha]))
    have pos := lightMass_nonneg xs (fun a ha=>(h a (by simp [ha])).1)
    have next (j) := mul_le_mul (show z.2≤z.1*w from bound) (sub j)
      (rationalMarks_nonneg xs (fun a ha=> ⟨(h a (by simp [ha])).1,(h a (by simp [ha])).2.1⟩) j)
      (mul_nonneg l hw)
    rw [unit_cons]
    cases b with
    | zero => exact mul_le_mul_of_nonneg_left (sub _) l
    | succ b => exact add_le_add (mul_le_mul_of_nonneg_left (sub _) l) (next b)

theorem weighted_lower (xs : List (ℚ×ℚ)) {w : ℚ} (hw : 0≤w)
    (h : ∀ z∈xs,0≤z.1 ∧ z.1*w≤z.2) (b : Nat) :
    lightMass xs*unitMarks xs.length w b ≤ rationalMarks xs b := by
  induction xs generalizing b with
  | nil => simp [lightMass,unitMarks]
  | cons z xs ih =>
    have ⟨l,bound⟩ := h z (by simp)
    have sub := ih (fun a ha=>h a (by simp [ha]))
    have pos := lightMass_nonneg xs (fun a ha=>(h a (by simp [ha])).1)
    have next (j) := mul_le_mul bound (sub j) (mul_nonneg pos (unit_nonneg xs.length hw j))
      ((mul_nonneg l hw).trans bound)
    rw [unit_cons]
    cases b with
    | zero => exact mul_le_mul_of_nonneg_left (sub _) l
    | succ b => exact add_le_add (mul_le_mul_of_nonneg_left (sub _) l) (next b)

private theorem mass_snoc (tail : List (ℚ×ℚ)) (A w : ℚ) :
    lightMass (tail++[(A,A*w)])=lightMass tail*A := by
  induction tail with
  | nil => simp [lightMass]
  | cons r tail ih =>
    change r.1*lightMass (tail++[(A,A*w)])=r.1*lightMass tail*A
    rw [ih,mul_assoc]

/-- Compare every coordinate at once. Large and small rows may have
different upper-to-lower ratios, and silent small rows are permitted. -/
theorem normalize_payment (small tail : List (ℚ×ℚ)) (v : Nat → ℚ) (K : Degree → ℚ)
    (w A : ℚ) (hw : 0≤w) (hA : 0≤A) (lengths : small.length=tail.length+1)
    (hs : ∀ z∈small,0≤z.1 ∧ 0≤z.2 ∧ z.2≤z.1*w)
    (hl : ∀ z∈tail,0≤z.1 ∧ z.1*w≤z.2)
    (credit : lightMass small≤lightMass tail*A) (kn : ∀ e,0≤K e)
    (slot : ∀ c, weightedQuad (rationalMarks [(A,A*w)]) c K≤v c) (b : Nat) :
    weightedQuad (rationalMarks small) b K≤applyRows tail v b := by
  let big := tail++[(A,A*w)]
  have len : small.length=big.length := by simpa [big] using lengths
  have mass : lightMass big=lightMass tail*A := mass_snoc tail A w
  have lb (z) (hz : z∈big) : 0≤z.1 ∧ z.1*w≤z.2 := by
    rcases List.mem_append.mp hz with mem|mem
    · exact hl _ mem
    · simp only [List.mem_singleton] at mem
      subst z; exact ⟨hA,le_rfl⟩
  have bounds (j) : rationalMarks small j≤rationalMarks big j := by
    apply (weighted_upper small hw hs j).trans
    rw [len]
    rw [←mass] at credit
    exact (mul_le_mul_of_nonneg_right credit (unit_nonneg big.length hw j)).trans (weighted_lower big hw lb j)
  have left := weightedQuad_weights_mono bounds b K kn
  dsimp only [big] at left
  rw [weighted_append] at left
  exact left.trans (applyRows_mono tail (fun z hz=>⟨(hl _ hz).1, (mul_nonneg (hl _ hz).1 hw).trans (hl _ hz).2⟩) slot b)

end Dary.Root.Telescope
