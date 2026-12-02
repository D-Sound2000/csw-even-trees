import Dary.CarryWindows
import Dary.CarryNoncarryAssembly

namespace Dary.Carry
open Dary.Profile

def rationalState (C : ℕ → ℕ → ℕ) (p n : ℕ) : ℚ × ℚ := (C p n, C (p+1) n)

theorem bilinear_marks (xs : List (ℚ×ℚ)) (x y : ℚ×ℚ) (j : ℕ) :
    bilinear (signedMarks xs) j x y = rationalMarks (x::y::xs) j := by
  have h := signedMarks_nat (x::y::xs) j
  simp only [signedMarks] at h
  rw [←h]
  unfold bilinear
  rw [show (j:ℤ)-2=j-1-1 by omega]
  ring1

theorem score_two_exceptions (C : ℕ → ℕ → ℕ) (k p b t u : ℕ) (xs : List ℕ) :
    (score C k p b (t::u::xs) : ℚ) =
      C k t + C k u + ((xs.map (C k)).sum : ℚ) +
      bilinear (signedMarks (xs.map (rationalState C p))) b
          (rationalState C p t) (rationalState C p u) := by
  rw [bilinear_marks]
  have h := rationalMarks_nat ((t::u::xs).map (columnState C p)) b
  simp only [List.map_cons,List.map_map] at h
  rw [score,Nat.cast_add]
  simp only [List.map_cons]
  rw [←h]
  simp [columnState,rationalState,Function.comp_def,add_assoc]
  rfl

/-- Digits with r=d designate the following carry; the formula stays valid. -/
theorem capacities_digits {d : ℕ} (hd : 0<d) (q r : ℕ) (hr : r≤d) :
    capacities d (d*q+r) =
      List.replicate (d-r) q ++ List.replicate r (q+1) := by
  by_cases h : r < d
  · obtain ⟨hq,hm⟩ := quotient_remainder d q r hd h
    simp [capacities,hq,hm]
  · have e : r=d := by omega
    subst r
    obtain ⟨hq,hm⟩ := quotient_remainder d (q+1) 0 hd hd
    rw [show d*(q+1)+0=d*q+d by ring1] at hq hm
    simp [capacities,hq,hm]

/-- At a noncarry separate the two changed slots from the succession
of child capacities. All endpoints including r=d−1 are covered. -/
theorem capacities_noncarry_neighbors (a b q : ℕ) :
    let d:=a+b+2
    let m:=d*q+(b+1)
    let xs:=List.replicate a q ++ List.replicate b (q+1)
    capacities d (m-1) = q::q::xs ∧
    (capacities d m).Perm (q::(q+1)::xs) ∧
    (capacities d (m+1)).Perm ((q+1)::(q+1)::xs) := by
  dsimp only
  rw [show (a+b+2)*q+(b+1)-1 = (a+b+2)*q+b by omega,
    show (a+b+2)*q+(b+1)+1 = (a+b+2)*q+(b+2) by omega]
  rw [capacities_digits (by omega : 0<a+b+2) _ _ (by omega),
    capacities_digits (by omega : 0<a+b+2) _ _ (by omega),
    capacities_digits (by omega : 0<a+b+2) _ _ (by omega)]
  rw [show a+b+2-b=a+2 by omega, show a+b+2-(b+1)=a+1 by omega,
    show a+b+2-(b+2)=a by omega]
  rw [List.replicate_succ (n:=a+1),List.replicate_succ (n:=a),
    List.replicate_succ (n:=b+1),List.replicate_succ (n:=b)]
  constructor
  · rfl
  constructor
  · exact List.Perm.cons q (perm_middle_nat _ _ _)
  · exact (perm_middle_nat _ _ _).trans (List.Perm.cons _ (perm_middle_nat _ _ _))

theorem countWindow_noncarry {d : ℕ} (hd : 2≤d) (p c a b q : ℕ) (he : d=a+b+2)
    (hc : c≤d) (hw : 2≤d*p+c) :
    let C := evenCount d hd
    let k := d*p+c
    let xs := List.replicate a q ++ List.replicate b (q+1)
    let cseq := signedMarks (xs.map (rationalState C p))
    let x := rationalState C p q
    let y := rationalState C p (q+1)
    let l : ℚ := C k q + C k (q+1) + ((xs.map (C k)).sum : ℚ)
    countWindow d hd k (d*q+(b+1)) =
      noncarryWindow l ((C k (q+1):ℚ)-C k q) (noncarryCross cseq c x y) := by
  dsimp only
  subst d
  let C := evenCount (a+b+2) hd
  let k := (a+b+2)*p+c
  let d := a+b+2
  let m := d*q+(b+1)
  let xs := List.replicate a q ++ List.replicate b (q+1)
  obtain ⟨hm,hc₀,hp⟩ := capacities_noncarry_neighbors a b q
  have em := evenCount_digits hd p c (m-1) hc hw
  have ec := evenCount_digits hd p c m hc hw
  have ep := evenCount_digits hd p c (m+1) hc hw
  dsimp only [m,d] at em ec ep
  rw [hm] at em
  rw [score_perm _ _ _ _ hc₀] at ec
  rw [score_perm _ _ _ _ hp] at ep
  have M := (congrArg (fun x : ℕ => (x:ℚ)) em).trans
    (score_two_exceptions C k p c q q xs)
  have Z := (congrArg (fun x : ℕ => (x:ℚ)) ec).trans
    (score_two_exceptions C k p c q (q+1) xs)
  have P := (congrArg (fun x : ℕ => (x:ℚ)) ep).trans
    (score_two_exceptions C k p c (q+1) (q+1) xs)
  unfold countWindow noncarryWindow noncarryCross
  congr 1 <;> dsimp only [C,k,xs] at M Z P <;> linarith only [M,Z,P]

end Dary.Carry
