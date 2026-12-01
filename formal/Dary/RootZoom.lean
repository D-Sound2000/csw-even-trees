import Dary.RootFactorial
import Dary.LeafIncidence

namespace Dary.Root.Zoom
open Profile Factorial

/-- Sum after distinguishing a slot. Each position, including repeated rows,
appears separately. -/
def mass (w : Row → Nat) (xs : List Row) (b : Nat) : Nat :=
  ((Factorial.point xs).map fun z => w z.1 * marks z.2 b).sum

private theorem scaled {α : Type} (n : Nat) (l : List α) (g : α → Nat) :
    (l.map (fun i => n*g i)).sum = n*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons h t ih => simp only [List.sum_cons,List.map_cons,ih,Nat.mul_add]

private theorem mass_zero (w : Row → Nat) (r : Row) (xs : List Row) :
    mass w (r::xs) 0 = w r*marks xs 0+r.1*mass w xs 0 := by
  simp only [mass,Factorial.point,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,marks_cons_zero]
  congr 1
  rw [←scaled]
  congr 2
  funext x
  ring1

private theorem mass_next (w : Row → Nat) (r : Row) (xs : List Row) (b : Nat) :
    mass w (r::xs) (b+1) =
      w r*marks xs (b+1)+r.1*mass w xs (b+1)+r.2*mass w xs b := by
  simp only [mass,Factorial.point,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,marks_cons_succ]
  rw [Nat.add_assoc,←scaled,←scaled,←mass_add_nat]
  congr 2
  congr 1
  funext x
  ring1

/-- Forgetting a distinguished marked position, or an unmarked one. -/
theorem high_mass (xs : List Row) (b : Nat) :
    mass Prod.snd xs b = (b+1)*marks xs (b+1) := by
  induction xs generalizing b with
  | nil => simp [mass,Factorial.point]
  | cons r xs ih =>
    cases b with
    | zero => rw [mass_zero,ih]; simp [Nat.add_comm]
    | succ b => rw [mass_next,ih,ih]; simp only [marks_cons_succ]; ring1

theorem low_mass (xs : List Row) (b : Nat) :
    mass Prod.fst xs b = (xs.length-b)*marks xs b := by
  induction xs generalizing b with
  | nil => simp [mass,Factorial.point]
  | cons r xs ih =>
    cases b with
    | zero => rw [mass_zero,ih]; simp only [Nat.sub_zero,List.length_cons,marks_cons_zero,Nat.succ_mul]; ring1
    | succ b =>
      rw [mass_next,ih,ih]
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub,marks_cons_succ]
      by_cases small : b<xs.length
      · have h : xs.length-b=(xs.length-(b+1))+1 := by omega
        rw [h]
        ring1
      · rw [marks_past xs (b+1) (by omega),show xs.length-b=0 by omega,
          show xs.length-(b+1)=0 by omega]
        simp

private theorem weighted_le (A B : Nat) (u v : Row → Nat) (xs : List Row)
    (h : ∀ r ∈ xs, A*u r≤B*v r) (j : Nat) :
    A*mass u xs j ≤ B*mass v xs j := by
  unfold mass
  rw [←scaled,←scaled]
  apply sum_map_mono
  intro z hz
  have H := h z.1 ((Factorial.reinsert hz).mem_iff.mpr (by simp))
  change A*(u z.1*marks z.2 j) ≤ B*(v z.1*marks z.2 j)
  simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (marks z.2 j) H

/-- Ratio of consecutive crossing coefficients lies between the smallest and
largest single-slot ratio after multiplication by (d-b)/(b+1). This statement
retains zeros at the support boundary and the last digit b=d-1. -/
theorem adjacent_sandwich (xs : List Row) (b lnum lden hnum hden : Nat)
    (lower : ∀ r ∈ xs, lnum*r.1≤lden*r.2) (upper : ∀ r ∈ xs, hden*r.2≤hnum*r.1) :
    lnum*((xs.length-b)*marks xs b) ≤ lden*((b+1)*marks xs (b+1)) ∧
    hden*((b+1)*marks xs (b+1)) ≤ hnum*((xs.length-b)*marks xs b) := by
  rw [←low_mass,←high_mass]
  exact ⟨weighted_le lnum lden _ _ _ lower b,weighted_le hden hnum _ _ _ upper b⟩

end Dary.Root.Zoom
