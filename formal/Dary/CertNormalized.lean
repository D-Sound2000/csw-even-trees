import Dary.Terminal

/-! Integer corner certificates for the normalized terminal comparison. A row of
capacity intervals can be joined independently of the evidence at its corners. -/
namespace Dary.CertNormalized
open Dary.Profile

def On (P : Nat → Prop) (lo hi : Nat) := ∀ n, lo ≤ n → n < hi → P n

theorem single {P : Nat → Prop} {a : Nat} (h : P a) : On P a (a+1) := by
  intro n lo hi
  obtain rfl : n = a := by omega
  exact h

theorem join {P : Nat → Prop} {a m b : Nat} (lhs : On P a m) (rhs : On P m b) :
    On P a b := by
  intro n lo hi
  by_cases cut : n < m
  · exact lhs n lo cut
  · exact rhs n (by omega) hi

def denseCut (d j : Nat) := (if d=3 then 5 else max d 6)*j/2
def digitLo (d : Nat) := (24+d-1)/d
def rowStop (d j : Nat) := if d=3 then 13*(j+1)+1 else 24*(j+1)

def growth (F : Nat → Nat → Nat) (d j l h a : Nat) : Prop :=
  let y := (d-1)*d*l
  1000001*(y+1)*F j h*F (j+1) (a+1) ≤ 1000000*y*F j (h+1)*F (j+1) a

def num (F : Nat → Nat → Nat) (j l a : Nat) := 1000001*F (j+1) a*F j l
def den (F : Nat → Nat → Nat) (j l a : Nat) := 1000000*F j a*F (j+1) l

def exponent (d l a : Nat) := (if d=3 then 2 else 1)+(d-1)*(d*l-2*a)
def credit (t j q : Nat) :=
  6*q^3 + 6*t*j*q^2 + 3*t*(t-1)*j^2*q + t*(t-1)*(t-2)*j^3

def payment (F : Nat → Nat → Nat) (d j l h a : Nat) : Prop :=
  let u := num F j l a
  let v := den F j l a
  (a ≤ d*j ∧ 0 < v ∧ u ≤ 2*v) ∨
    (2*a ≤ d*l ∧ u < 2*v ∧ 24*v*(h+1)^3 ≤ credit (exponent d l a) j (h+1)*(2*v-u))

/-- A usable corner for a concrete cell. All comparisons here retain the
mathematical recurrence F. The enclosing rows can cross any number of residues. -/
def corner (F : Nat → Nat → Nat) (d j s x : Nat) : Prop :=
  x < denseCut d j ∨
    (j < s ∧ ((∃ l h a, j < l ∧ l ≤ a ∧ l ≤ s ∧ s ≤ h ∧ a ≤ x ∧ growth F d j l h a) ∨
       (∃ l h a, j < l ∧ l ≤ a ∧ l ≤ s ∧ s ≤ h ∧ x+1 ≤ a ∧ payment F d j l h a)))

def row (F : Nat → Nat → Nat) (d j s : Nat) : Prop :=
  ∀ x, s ≤ x → x ≤ Dary.Terminal.top d j s → corner F d j s x

theorem denseRows {F : Nat → Nat → Nat} {d j l h : Nat}
    (cut : Dary.Terminal.top d j h < max l (denseCut d j)) :
    On (row F d j) l (h+1) := by
  intro s hl hh x sx hx
  have top := Dary.Terminal.top_mono (d:=d) (j:=j) (show s ≤ h by omega)
  left
  omega

theorem mixedRows {F : Nat → Nat → Nat} {d j l h a : Nat} (start : j < l) (la : l ≤ a)
    (right : Dary.Terminal.top d j h < a ∨ growth F d j l h a)
    (leftBranch : a ≤ max l (denseCut d j) ∨ payment F d j l h a) :
    On (row F d j) l (h+1) := by
  intro s hl hh x sx hx
  by_cases dense : x < denseCut d j
  · exact Or.inl dense
  right
  refine ⟨by omega, ?_⟩
  have sh : s ≤ h := by omega
  have top := Dary.Terminal.top_mono (d:=d) (j:=j) sh
  by_cases ax : a ≤ x
  · rcases right with unreachable|cornerGrowth
    · omega
    · exact Or.inl ⟨l,h,a,start,la,hl,sh,ax,cornerGrowth⟩
  · rcases leftBranch with unreachable|pay
    · omega
    · exact Or.inr ⟨l,h,a,start,la,hl,sh,by omega,pay⟩

def digit (d j : Nat) : Prop := ∀ hd : 2 ≤ d, On (row (evenCount d hd) d j) j (rowStop d j)
def degree (d : Nat) : Prop := On (digit d) (digitLo d) (d*digitLo d)

end Dary.CertNormalized
