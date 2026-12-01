import Dary.RootNumeric
import Dary.CarryWindows
import Dary.ProfileMultiplicity

namespace Dary.Root.Factorial
open Profile

abbrev Row := Nat × Nat

def addRow (a b : Row) : Row := (a.1+b.1,a.2+b.2)

def total (xs : List Row) : Row := ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

theorem total_perm {xs ys : List Row} (p : xs.Perm ys) : total xs = total ys :=
  Prod.ext (natSum_perm (p.map _)) (natSum_perm (p.map _))

theorem marks_add (a b : Row) (xs : List Row) (j : Nat) :
    marks (addRow a b :: xs) j = marks (a::xs) j+marks (b::xs) j := by
  cases j <;> simp [addRow] <;> ring1

def point : List Row → List (Row × List Row)
  | [] => []
  | x :: xs => (x,xs)::((point xs).map fun p => (p.1,x::p.2))

theorem reinsert {xs : List Row} {z : Row × List Row} (h : z ∈ point xs) :
    xs.Perm (z.1::z.2) := by
  induction xs generalizing z with
  | nil => simp [point] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hz|hz
    · subst z; rfl
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact ((ih hv).cons _).trans (List.Perm.swap _ _ _)

theorem point_first (xs : List Row) : (point xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [point,List.map_map,Function.comp_def,ih]

theorem expand_first (xs rest : List Row) (j : Nat) :
    marks (total xs::rest) j = ((point xs).map (fun p => marks (p.1::rest) j)).sum := by
  have formula (ys : List Row) :
      marks (total ys::rest) j = (ys.map (fun y => marks (y::rest) j)).sum := by
    induction ys with
    | nil => cases j <;> simp [total]
    | cons a ys ih =>
      change marks (addRow a (total ys)::rest) j = _
      rw [marks_add,ih]; rfl
  rw [formula]
  conv_lhs => rw [←point_first xs]
  simp [List.map_map,Function.comp_def]

theorem sum_maps_le {α : Type} (xs : List α) (f g : α → Nat) (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

theorem power_mono (m : Nat) (a b : Row) (h : a.1≤b.1 ∧ a.2≤b.2)
    (rest : List Row) (j : Nat) :
    marks (List.replicate m a++rest) j ≤ marks (List.replicate m b++rest) j := by
  apply marks_monotone
  apply Carry.append_forall₂ (Carry.replicate_forall₂ (R := fun x y : Row => x.1≤y.1 ∧ x.2≤y.2) m h)
  induction rest with
  | nil => exact .nil
  | cons h t ih => exact .cons ⟨le_rfl,le_rfl⟩ ih

theorem power_add (m : Nat) (a b : Row) (rest : List Row) (j : Nat) :
    marks (List.replicate (m+1) a++rest) j + marks (List.replicate (m+1) b++rest) j ≤
      marks (List.replicate (m+1) (addRow a b)++rest) j := by
  have one (r : Row) (h : r.1≤(addRow a b).1 ∧ r.2≤(addRow a b).2) :
      marks (r::(List.replicate m r++rest)) j ≤ marks (r::(List.replicate m (addRow a b)++rest)) j := by
    cases j with
    | zero => exact Nat.mul_le_mul_left _ (power_mono m r _ h rest 0)
    | succ j =>
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (power_mono m r _ h rest (j+1)))
        (Nat.mul_le_mul_left _ (power_mono m r _ h rest j))
  simp only [List.replicate_succ,List.cons_append,marks_add]
  exact Nat.add_le_add (one a ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩)
    (one b ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩)

private theorem rotate (a : Row) (xs rest : List Row) (j : Nat) :
    marks (xs++a::rest) j = marks (a::(xs++rest)) j := marks_perm List.perm_middle j

private theorem const_sum {α : Type} (xs : List α) (u : Nat) :
    (xs.map (fun _ => u)).sum = xs.length*u := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- A repeated sum counts each assignment of distinct slot positions at least
once for every permutation of those positions. -/
theorem distinct_bound (xs rest : List Row) (j : Nat) :
    xs.length.factorial * marks (xs++rest) j ≤ marks (List.replicate xs.length (total xs)++rest) j := by
  generalize en : xs.length=n
  induction n generalizing rest xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero en
    subst xs; simp
  | succ n ih =>
    have count : (point xs).length=n+1 := by
      have len := congrArg List.length (point_first xs)
      simpa [en] using len
    rw [List.replicate_succ,List.cons_append, expand_first]
    have inner (p : Row × List Row) (mem : p ∈ point xs) :
        n.factorial * marks (xs++rest) j ≤ marks (p.1::(List.replicate n (total xs)++rest)) j := by
      have perm := reinsert mem
      have len : p.2.length=n := by have e:=perm.length_eq; simp only [List.length_cons] at e; omega
      have hsum : total xs = addRow p.1 (total p.2) := total_perm perm
      have bound := ih p.2 (p.1::rest) len
      have eq : marks (xs++rest) j = marks (p.2++p.1::rest) j :=
        marks_perm ((perm.append_right rest).trans List.perm_middle.symm) _
      rw [eq]
      calc
        _ ≤ marks (List.replicate n (total p.2)++p.1::rest) j := bound
        _ ≤ marks (List.replicate n (total xs)++p.1::rest) j :=
          power_mono _ _ _ (by rw [hsum]; exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩) _ _
        _ = _ := rotate _ _ _ _
    have sums := sum_maps_le (point xs) (fun _ => n.factorial*marks (xs++rest) j) _ inner
    simpa only [const_sum,count,Nat.factorial_succ,Nat.mul_assoc] using sums

private theorem add_sum {α : Type} (xs : List α) (f : α → Nat) (u : Nat) :
    (xs.map (fun p => f p+u)).sum = (xs.map f).sum + xs.length*u := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]; omega

/-- Assignments entirely in one slot and assignments using every slot once
are disjoint when there are at least two slots. The bound retains both parts. -/
theorem distinct_and_within (xs : List Row) (hx : 2≤xs.length) (j : Nat) :
    (xs.map (fun r => marks (List.replicate xs.length r) j)).sum +
      xs.length.factorial * marks xs j ≤ marks (List.replicate xs.length (total xs)) j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hx
  have len : xs.length=(m+1)+1 := by omega
  let n := m+1
  have count : (point xs).length=xs.length := by
    simpa using congrArg List.length (point_first xs)
  have inner (z : Row × List Row) (mem : z ∈ point xs) :
      marks (List.replicate xs.length z.1) j+n.factorial*marks xs j ≤
        marks (z.1::List.replicate n (total xs)) j := by
    have perm := reinsert mem
    have num : z.2.length=n := by have e:=perm.length_eq; simp only [List.length_cons] at e; dsimp [n]; omega
    have whole : total xs = addRow z.1 (total z.2) := total_perm perm
    have eq : marks (z.2++[z.1]) j=marks xs j := by
      rw [rotate]; simpa using (marks_perm perm j).symm
    have distinct := distinct_bound z.2 [z.1] j
    rw [eq,num] at distinct
    have mon := Nat.add_le_add_left distinct (marks (List.replicate n z.1++[z.1]) j)
    have sum := power_add m z.1 (total z.2) [z.1] j
    rw [←whole] at sum
    have h := mon.trans sum
    simpa only [rotate,List.append_nil,len,List.replicate_succ (n:=m+1),n] using h
  have h := sum_maps_le (point xs) _ _ inner
  rw [add_sum, count, ←expand_first xs (List.replicate n (total xs)) j] at h
  have mapEq : ((point xs).map (fun p => marks (List.replicate xs.length p.1) j)) =
    xs.map (fun p => marks (List.replicate xs.length p) j) := by
    conv_rhs => arg 2; rw [←point_first xs]
    simp [List.map_map,Function.comp_def]
  rw [mapEq] at h
  simpa only [len,Nat.factorial_succ,Nat.mul_assoc,List.replicate_succ (n:=m+1),n] using h

private theorem contained_bound {d w : Nat} (hd : 2≤d) (hw : 1≤w) (xs : List Nat) :
    (xs.map (evenCount d hd w)).sum ≤ evenCount d hd w xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact (Nat.add_le_add_left ih _).trans (Carry.evenCount_superadd hd hw a xs.sum)

private theorem scale_sum {α : Type} (u : Nat) (xs : List α) (f : α → Nat) :
    u*(xs.map f).sum = (xs.map (fun x => u*f x)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Nat.mul_add,ih]

/-- The multiplicity bound for every target digit, including the endpoint b=d.
All inputs are actual even-host counts through the proved source-profile theorem. -/
theorem factorial_profile {d p b : Nat} (hd : 2≤d) (hp : 1≤p) (hb : b≤d) (n : Nat) :
    d.factorial * evenCount d hd (d*p+b) n ≤
      d.choose b * evenCount d hd p n ^ (d-b) * evenCount d hd (p+1) n ^ b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let C := evenCount d hd
    let caps := capacities d n
    let row := Carry.columnState C p
    let rows := caps.map row
    have hw : d≤d*p+b := by have := Nat.mul_le_mul_left d hp; omega
    by_cases un : n<d*p+b
    · simp [evenCount_past d hd un]
    have hl : rows.length=d := by simpa [rows,caps] using capacities_length d n (by omega)
    have hsum : caps.sum=n := Carry.capacities_sum d n (by omega)
    have smaller (v : Nat) (h : v ∈ caps) : v<n := by
      by_cases dn : d<n
      · exact capacities_strict d n hd dn h
      · have hn : n=d := by omega
        have ev : v=1 := by
          have mem : v ∈ List.replicate d 1 := by simpa [caps,hn,capacities,Nat.div_self (by omega : 0<d)] using h
          exact (List.mem_replicate.mp mem).2
        omega
    have inside := sum_maps_le caps (fun v => d.factorial*C (d*p+b) v)
      (fun v => marks (List.replicate d (row v)) b) (fun v hv => by
        simpa only [row,Carry.columnState,marks_replicate,C] using ih v (smaller v hv))
    rw [←scale_sum] at inside
    have whole := distinct_and_within rows (by omega) b
    rw [hl] at whole
    have htot : (total rows).1 ≤ C p n ∧ (total rows).2 ≤ C (p+1) n := by
      constructor
      · simpa [total,rows,row,Carry.columnState,List.map_map,Function.comp_def,hsum,C] using
          (contained_bound hd hp caps)
      · simpa [total,rows,row,Carry.columnState,List.map_map,Function.comp_def,hsum,C] using
          (contained_bound hd (by omega : 1≤p+1) caps)
    have outer := power_mono d (total rows) (C p n,C (p+1) n) htot [] b
    simp only [List.append_nil,marks_replicate] at outer
    have merged := whole.trans outer
    change d.factorial * C (d*p+b) n ≤ _
    have eq := Carry.evenCount_digits hd p b n hb (by omega)
    change C (d*p+b) n = (caps.map (C (d*p+b))).sum + marks rows b at eq
    rw [eq,Nat.mul_add]
    apply (Nat.add_le_add_right inside _).trans
    simpa only [rows,List.map_map,Function.comp_def] using merged

end Dary.Root.Factorial
