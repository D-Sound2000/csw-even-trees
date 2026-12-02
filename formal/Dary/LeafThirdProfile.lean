import Dary.LeafTripleCurves
import Dary.CarryNoncarryWindows

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

abbrev RRow := ℚ×ℚ

def natRow (d : Nat) (hd : 2≤d) (n : Nat) : Nat×Nat :=
  (evenCount d hd 2 n,evenCount d hd 3 n)
def castRow (x : Nat×Nat) : RRow := ((x.1:ℚ),x.2)
def state (d : Nat) (hd : 2≤d) (n : Nat) : RRow := castRow (natRow d hd n)
def deriv (d : Nat) (hd : 2≤d) (n : Nat) : RRow := ((n:ℚ),tripleU d hd n)
def accel (d : Nat) (hd : 2≤d) (n : Nat) : RRow := (1,tripleW d hd n)
def sumRow (a b : RRow) : RRow := (a.1+b.1,a.2+b.2)
def scaleRow (u : ℚ) (a : RRow) : RRow := (u*a.1,u*a.2)

theorem state_inc {d : Nat} (hd : 2≤d) (n : Nat) :
    state d hd (n+1) = sumRow (state d hd n) (deriv d hd n) := by
  have h2 := telescoped_increment hd 2 n
  rw [increment_two] at h2
  have h3 := telescoped_increment hd 3 n
  ext <;> simp only [state,castRow,natRow,sumRow,deriv,tripleU,←h2,←h3,Nat.cast_add]

theorem deriv_inc {d : Nat} (hd : 2≤d) (n : Nat) :
    deriv d hd (n+1) = sumRow (deriv d hd n) (accel d hd n) := by
  simp [deriv,sumRow,accel,tripleW]

def rowLE (x y : RRow) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def PositiveRow (x : RRow) := 0≤x.1 ∧ 0≤x.2

theorem mono_coeff {xs ys : List RRow} (p : List.Forall₂ rowLE xs ys)
    (hc : ∀ t ∈ xs, PositiveRow t) (b : Nat) :
    rationalMarks xs b ≤ rationalMarks ys b := by
  induction p generalizing b with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    have pos := hc x (by simp)
    have nonneg := rationalMarks_nonneg xs (fun t ht => hc _ (by simp [ht]))
    have comp := ih (fun t ht => hc _ (by simp [ht]))
    have h0 j := mul_le_mul h.1 (comp j) (nonneg _) (pos.1.trans h.1)
    have h1 j := mul_le_mul h.2 (comp j) (nonneg _) (pos.2.trans h.2)
    cases b with
    | zero => exact h0 _
    | succ b => exact add_le_add (h0 _) (h1 _)

theorem perm_coeff {xs ys : List RRow} (h : xs.Perm ys) (b : Nat) :
    rationalMarks xs b=rationalMarks ys b := by
  induction h generalizing b with
  | nil => rfl
  | cons a _ ih => cases b <;> simp [rationalMarks,ih]
  | swap a c xs =>
    rcases b with _ | (_ | j) <;> simp [rationalMarks] <;> ring1
  | trans _ _ h1 h2 => exact (h1 b).trans (h2 b)

theorem add_head (x y : RRow) (tail : List RRow) (b : Nat) :
    rationalMarks (sumRow x y::tail) b=rationalMarks (x::tail) b+rationalMarks (y::tail) b := by
  cases b <;> simp [rationalMarks,sumRow] <;> ring1

theorem scale_head (u : ℚ) (x : RRow) (tail : List RRow) (b : Nat) :
    rationalMarks (scaleRow u x::tail) b=u*rationalMarks (x::tail) b := by
  cases b <;> simp [rationalMarks,scaleRow] <;> ring1

theorem scale_all (u : ℚ) (xs : List RRow) (b : Nat) :
    rationalMarks (xs.map (scaleRow u)) b = u^xs.length * rationalMarks xs b := by
  induction xs generalizing b with
  | nil => cases b <;> simp [rationalMarks]
  | cons a xs ih =>
    cases b <;> simp [rationalMarks,scaleRow,ih,pow_succ] <;> ring1

/-- The same row representation also handles b=d, the all-high endpoint at
which the canonical quotient in the target recurrence changes. -/
theorem score_closed {d b : Nat} (hd : 2≤d) (hb : b≤d) {xs : List Nat} (hlen : xs.length=d) :
    partitionScore d hd (2*d+b) xs =
      (xs.map (evenCount d hd (2*d+b))).sum + marks (xs.map (natRow d hd)) b := by
  unfold partitionScore
  congr 1
  rcases Nat.eq_or_lt_of_le hb with rfl | h
  · have hh : 2*b+b=b*3+0 := by ring1
    have qr := quotient_remainder b 3 0 (by omega) (by omega)
    rw [←hh] at qr
    rw [qr.1,qr.2,marks_zero]
    have ht := marks_top (xs.map (natRow b hd))
    rw [show (xs.map (natRow b hd)).length=b by simp [hlen]] at ht
    simpa [List.map_map,Function.comp_def,natRow] using ht.symm
  · have qr := quotient_remainder d 2 b (by omega) h
    rw [Nat.mul_comm d 2] at qr
    rw [qr.1,qr.2]
    rfl

def targetU (d : Nat) (hd : 2≤d) (b n : Nat) : ℚ := (increment (evenCount d hd) (2*d+b) n : Nat)

theorem increment_closed {d b : Nat} (hd : 2≤d) (hb : b≤d) (n : Nat) :
    targetU d hd b n = targetU d hd b (n/d) +
      rationalMarks (deriv d hd (n/d)::(siblings d n).map (state d hd)) b := by
  let C := evenCount d hd
  let q:=n/d
  let xs:=siblings d n
  have hr : (increment (evenCount d hd) (2*d+b) n : Nat) =
      increment (evenCount d hd) (2*d+b) q +
      marks ((increment C 2 q,increment C 3 q)::xs.map (natRow d hd)) b := by
    rw [evenCount_increment hd (show 2≤2*d+b by omega)]
    congr 1
    rcases Nat.eq_or_lt_of_le hb with rfl | h
    · have hh : 2*b+b=b*3+0 := by ring1
      have qr := quotient_remainder b 3 0 (by omega) (by omega)
      rw [←hh] at qr
      rw [qr.1,qr.2,marks_zero]
      have ht := marks_top ((increment C 2 q,increment C 3 q)::xs.map (natRow b hd))
      rw [show ((increment C 2 q,increment C 3 q)::xs.map (natRow b hd)).length=b by
        simp [xs,siblings_length b n (by omega)]; omega] at ht
      simpa [C,natRow,columnState,List.map_map,Function.comp_def,q,xs] using ht.symm
    · have qr := quotient_remainder d 2 b (by omega) h
      rw [Nat.mul_comm d 2] at qr
      rw [qr.1,qr.2]
      rfl
  unfold targetU
  rw [hr,Nat.cast_add]
  congr 1
  have h := (rationalMarks_nat ((increment C 2 q,increment C 3 q)::xs.map (natRow d hd)) b).symm
  simpa [C,increment_two,castRow,state,deriv,tripleU,List.map_map,Function.comp_def,q,xs]
    using h

end Dary.Root.Triple
