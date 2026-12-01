import Dary.ProfileEquations

/-! A bottom-up table with a proved link to the exact balanced recurrence. -/
namespace Dary.Profile
abbrev Rows := Array (Array Nat)

def readCell (rows : Rows) (k n : Nat) : Nat := (rows.getD n #[]).getD k 0

/-- Compute a row from already stored lower host sizes. -/
def nextCell (d n k : Nat) (T : Rows) : Nat :=
  if k=0 then 1 else if k=1 then n else if n<k then 0 else if n≤d then n.choose k else
    balancedStep d k n (fun i => readCell T i (n/d)) (fun i => readCell T i (n/d+1))

def buildRows (d maxWidth : Nat) : Nat → Rows
  | 0 => #[]
  | n+1 =>
    let T := buildRows d maxWidth n
    T.push (Array.ofFn fun (i : Fin (maxWidth+1)) => nextCell d n i.val T)

@[simp] theorem buildRows_size (d w N : Nat) : (buildRows d w N).size = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [buildRows, ih]

theorem nextCell_correct {d n k w : Nat} (hd : 2 ≤ d) (hk : k ≤ w) (T : Rows)
    (prior : ∀ i m, i ≤ w → m<n → readCell T i m = evenCount d hd i m) :
    nextCell d n k T = evenCount d hd k n := by
  rw [nextCell, evenCount]
  by_cases h0 : k=0
  · simp [h0]
  by_cases h1 : k=1
  · simp [h1]
  by_cases hkn : n<k
  · simp [hkn]
  by_cases hnd : n≤d
  · simp [hnd]
  simp only [h0, h1, hkn, hnd, if_false, dite_false]
  have q := Nat.div_mul_le_self n d
  have h2 := Nat.mul_le_mul_left (n/d) hd
  have kq := Nat.div_mul_le_self k d
  have k2 := Nat.mul_le_mul_left (k/d) hd
  have hlo : n/d < n := by omega
  have hhi : n/d+1 < n := by omega
  have kp : k/d ≤ w := by omega
  have kg : k/d+1 ≤ w := by omega
  simp only [balancedStep, prior k _ hk hlo, prior k _ hk hhi, prior _ _ kp hlo,
    prior _ _ kp hhi, prior _ _ kg hlo, prior _ _ kg hhi]

/-- Every supported table entry equals the unbounded mathematical recurrence.
The zero defaults are unreachable where this theorem is invoked. -/
theorem buildRows_correct (d : Nat) (hd : 2 ≤ d) (w N : Nat) :
    ∀ k n, k ≤ w → n < N → readCell (buildRows d w N) k n = evenCount d hd k n := by
  induction N with
  | zero => intro k n hk hn; omega
  | succ N ih =>
    intro k n hk hn
    by_cases heq : n=N
    · subst n
      unfold buildRows readCell
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      simp only [buildRows_size, if_pos rfl, if_true, Option.getD_some]
      rw [Array.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.getD_some, Array.getElem_ofFn]
      exact nextCell_correct hd hk _ (fun i m hi hm => ih i m hi hm)
    · have hsmall : n<N := by omega
      unfold buildRows readCell
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      simp only [buildRows_size, heq, if_false]
      simpa only [readCell, Array.getD_eq_getD_getElem?] using ih k n hk hsmall

end Dary.Profile
