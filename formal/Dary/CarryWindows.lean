import Dary.CarryConvex
import Dary.CarryAssembly

namespace Dary.Carry
open Dary.Profile

/-- An actual column of even-pattern counts at the three consecutive
host sizes centered at n. We use the n=0 extension only in lower cells. -/
def countWindow (d : ℕ) (hd : 2 ≤ d) (k n : ℕ) : Window :=
  ⟨evenCount d hd k (n-1), evenCount d hd k n, evenCount d hd k (n+1)⟩

theorem countWindow_fwd {d : ℕ} (hd : 2 ≤ d) (k n : ℕ) :
    (countWindow d hd k n).fwd = increment (evenCount d hd) k n := by
  simp only [countWindow,Window.fwd,increment,Nat.cast_sub (evenCount_mono_step hd n k)]

theorem countWindow_back {d : ℕ} (hd : 2 ≤ d) (k n : ℕ) :
    (countWindow d hd k (n+1)).back = increment (evenCount d hd) k n := by
  simp only [countWindow,Window.back,increment,Nat.add_one_sub_one,
    Nat.cast_sub (evenCount_mono_step hd n k)]

theorem countWindow_second_nonneg {d : ℕ} (hd : 2 ≤ d) (k n : ℕ) :
    0 ≤ (countWindow d hd k n).second := by
  cases n with
  | zero =>
    rw [Window.second,countWindow_fwd]
    simp [Window.back,countWindow]
  | succ n =>
    rw [Window.second,countWindow_fwd,countWindow_back,sub_nonneg]
    exact_mod_cast evenCount_increment_mono_step hd n k

/-- Selecting all d high-width positions agrees with selecting no high
positions after increasing the small width by one. -/
theorem marks_endpoint (C : ℕ → ℕ → ℕ) (p : ℕ) (xs : List ℕ) :
    marks (xs.map (columnState C p)) xs.length =
    marks (xs.map (columnState C (p+1))) 0 := by
  have h := marks_top (xs.map (columnState C p))
  simpa [marks_zero,columnState,List.map_map,Function.comp_def] using h

/-- The unnormalized endpoint b=d follows from the same balanced tree
as the next column's b=0. This convention matters for adjacent widths. -/
theorem evenCount_digits {d : ℕ} (hd : 2 ≤ d) (p b n : ℕ)
    (hb : b ≤ d) (hw : 2 ≤ d*p+b) :
    evenCount d hd (d*p+b) n = score (evenCount d hd) (d*p+b) p b (capacities d n) := by
  rw [evenCount_score hd hw]
  by_cases h : b<d
  · obtain ⟨hq,hr⟩ := quotient_remainder d p b (by omega) h
    rw [hq,hr]
  · have eq : b=d := by omega
    subst b
    obtain ⟨hq,hr⟩ := quotient_remainder d (p+1) 0 (by omega) (by omega)
    rw [show d*(p+1)+0=d*p+d by ring1] at hq hr
    rw [hq,hr]
    unfold score
    congr 1
    simpa only [capacities_length d n (by omega : 0<d)] using
      (marks_endpoint (evenCount d hd) p (capacities d n)).symm

/-- The root count for a single exceptional host slot at capacity t. -/
theorem score_one_exception (C : ℕ → ℕ → ℕ) (k p b D q t : ℕ) :
    (score C k p b (t::List.replicate D q) : ℚ) =
      C k t + (D:ℚ)*C k q +
      oneSlot D b (C p q) (C (p+1) q) (C p t) (C (p+1) t) := by
  rw [oneSlot_eq_marks]
  simp [score,sum_replicate_nat,columnState]

theorem capacities_center_neighbors (D q : ℕ) :
    capacities (D+2) ((D+2)*(q+1)-1) =
       q::List.replicate (D+1) (q+1) ∧
    capacities (D+2) ((D+2)*(q+1)) =
       (q+1)::List.replicate (D+1) (q+1) ∧
    (capacities (D+2) ((D+2)*(q+1)+1)).Perm
       ((q+1+1)::List.replicate (D+1) (q+1)) := by
  have hp : 0<D+2 := by omega
  have e : (D+2)*(q+1)-1=(D+2)*q+(D+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  obtain ⟨qp,rp⟩ := quotient_remainder (D+2) q (D+1) hp (by omega)
  obtain ⟨qc,rc⟩ := quotient_remainder (D+2) (q+1) 0 hp hp
  simp only [Nat.add_zero] at qc rc
  obtain ⟨qn,rn⟩ := quotient_remainder (D+2) (q+1) 1 hp (by omega)
  simp only [capacities,e,qp,rp,qc,rc,qn,rn]
  simp only [Nat.add_sub_cancel_left,Nat.sub_zero,Nat.add_one_sub_one,
    List.replicate_one,List.replicate_zero,List.append_nil,List.singleton_append]
  constructor
  · simp
  constructor
  · exact List.replicate_succ ..
  · simpa using perm_middle_nat (q+1+1) (List.replicate (D+1) (q+1)) []

/-- The algebraic carry window is exactly the source-recursive counting
column, for every adjacent profile including b=0 and b=d. -/
theorem countWindow_carry {d : ℕ} (hd : 2 ≤ d) (p b q : ℕ)
    (hb : b ≤ d) (hw : 2 ≤ d*p+b) :
    countWindow d hd (d*p+b) (d*(q+1)) =
      carryWindow d (countWindow d hd (d*p+b) (q+1))
        (profWindow d b (countWindow d hd p (q+1)) (countWindow d hd (p+1) (q+1))) := by
  obtain ⟨D,de⟩ := Nat.exists_eq_add_of_le hd
  have e : d=D+2 := by omega
  clear de
  subst d
  let C := evenCount (D+2) hd
  let k := (D+2)*p+b
  let m := (D+2)*(q+1)
  obtain ⟨hm,hc,hp⟩ := capacities_center_neighbors D q
  have em := evenCount_digits hd p b (m-1) hb hw
  have ec := evenCount_digits hd p b m hb hw
  have ep := evenCount_digits hd p b (m+1) hb hw
  dsimp [m] at em ec ep
  rw [hm] at em
  rw [hc] at ec
  rw [score_perm _ _ _ _ hp] at ep
  let J := fun t => oneSlot (D+1) b (C p (q+1)) (C (p+1) (q+1)) (C p t) (C (p+1) t)
  have M (t : ℕ) : (score C k p b (t::List.replicate (D+1) (q+1)) : ℚ)
      = C k t + ((D+1:ℕ):ℚ)*C k (q+1)+ J t := score_one_exception ..
  have em' := (congrArg (fun x : ℕ => (x:ℚ)) em).trans (M q)
  have ec' := (congrArg (fun x : ℕ => (x:ℚ)) ec).trans (M (q+1))
  have ep' := (congrArg (fun x : ℕ => (x:ℚ)) ep).trans (M (q+1+1))
  rw [profWindow_eq_oneSlot (D+1)]
  unfold countWindow carryWindow
  congr 1 <;>
    simp only [countWindow,carryWindow,Window.back,Window.fwd,Nat.add_one_sub_one] <;>
    dsimp [J,C,k] at em' ec' ep' <;> push_cast at em' ec' ep' ⊢ <;> linarith only [em',ec',ep']

end Dary.Carry
