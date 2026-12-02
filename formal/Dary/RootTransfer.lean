import Dary.RootNumeric
import Dary.CarryTable

namespace Dary.Root
open Dary.Profile

/-- Sum of squared capacities. A transfer between extreme capacities lowers it. -/
def squareSum (xs : List Nat) : Nat := (xs.map fun x => x*x).sum

theorem squareSum_perm {xs ys : List Nat} (p : xs.Perm ys) : squareSum xs = squareSum ys :=
  natSum_perm (p.map _)

theorem square_transfer (s x : Nat) (middle : List Nat) (h : s+2 ≤ x) :
    squareSum ((s+1)::(x-1)::middle) < squareSum (s::x::middle) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
  rw [ht]
  have e : s+2+t-1 = s+1+t := by omega
  simp only [squareSum, List.map_cons, List.sum_cons, e]
  nlinarith

private theorem pack_two (xs : List Nat) (s : Nat) (h : ∀ i ∈ xs, i=s ∨ i=s+1) :
    ∃ a b : Nat, xs.Perm (List.replicate a s ++ List.replicate b (s+1)) := by
  induction xs with
  | nil => exact ⟨0,0,.nil⟩
  | cons x xs ih =>
    obtain ⟨a,b,hp⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rcases h x (by simp) with lo | hi
    · subst x
      exact ⟨a+1,b,by simpa only [List.replicate_succ,List.cons_append] using hp.cons s⟩
    · subst x
      exact ⟨a,b+1,by simpa only [List.replicate_succ] using List.perm_cons_append_cons (s+1) hp⟩

/-- The capacity vector is determined up to permutation by its length, sum,
and the fact that all entries are the minimum or its successor. -/
theorem canonical_center {xs : List Nat} {s d : Nat} (hlen : xs.length=d)
    (hs : s ∈ xs) (h : ∀ i ∈ xs, i=s ∨ i=s+1) : xs.Perm (capacities d xs.sum) := by
  obtain ⟨a,b,hp⟩ := pack_two xs s h
  have hab : a+b=d := by simpa only [List.length_append,List.length_replicate,hlen] using hp.length_eq.symm
  have ha : 0 < a := by
    by_contra! ha
    have ha0 : a=0 := by omega
    have hmem := hp.mem_iff.mp hs
    simp [ha0,List.mem_replicate] at hmem
  have hsum : xs.sum=d*s+b := by
    calc
      xs.sum = a*s + b*(s+1) := by
        simpa only [Carry.sum_append_nat,Carry.sum_replicate_nat] using natSum_perm hp
      _ = d*s+b := by rw [←hab]; ring1
  have hb : b < d := by omega
  have hm : xs.sum%d=b := by rw [hsum,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have hq : xs.sum/d=s := by rw [hsum,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hb,Nat.add_zero]
  simpa only [capacities,hm,hq,show d-b=a by omega] using hp

/-- Given a nonempty root, select a least and a greatest entry. -/
theorem list_extremes {xs : List Nat} (hn : xs ≠ []) :
    ∃ s x, s ∈ xs ∧ x ∈ xs ∧ (∀ i ∈ xs, s ≤ i) ∧ ∀ i ∈ xs, i ≤ x := by
  cases es : xs.min? with
  | none => exact (hn (List.min?_eq_none_iff.mp es)).elim
  | some s =>
    cases ex : xs.max? with
    | none => exact (hn (List.max?_eq_none_iff.mp ex)).elim
    | some x =>
      have hmin := (List.min?_eq_some_iff (fun a : Nat => Nat.le_refl a)
        (fun a b => by omega) (fun a b c => by omega)).mp es
      have hmax := (List.max?_eq_some_iff (fun a : Nat => Nat.le_refl a)
        (fun a b => by omega) (fun a b c => by omega)).mp ex
      exact ⟨s,x,hmin.1,hmax.1,hmin.2,hmax.2⟩

/-- It is sufficient to dominate the score at the extreme pair or to improve
its one-leaf transfer. The alternative permits strictly losing transfers. -/
def ExtremeStep (d : Nat) (hd : 2 ≤ d) (k : Nat) : Prop :=
  ∀ (s x : Nat) (mid : List Nat), mid.length+2=d → s+2 ≤ x →
    (∀ t ∈ mid, s ≤ t ∧ t ≤ x) → 2 ≤ (positives (s::x::mid)).length →
    k ≤ (s::x::mid).sum →
    partitionScore d hd k (s::x::mid) ≤ evenCount d hd k (s::x::mid).sum ∨
    partitionScore d hd k (s::x::mid) ≤ partitionScore d hd k ((s+1)::(x-1)::mid)

/-- Well-founded descent on square sums, with zero coordinates permitted. -/
theorem numeric_at_of_extreme_step {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (step : ExtremeStep d hd k) (xs : List Nat) (hlen : xs.length=d)
    (hp : 2 ≤ (positives xs).length) (hkn : k ≤ xs.sum) :
    partitionScore d hd k xs ≤ evenCount d hd k xs.sum := by
  generalize en : squareSum xs = N
  induction N using Nat.strong_induction_on generalizing xs with
  | h N ih =>
    have hn : xs ≠ [] := by intro h; subst xs; simp at hlen; omega
    obtain ⟨s,x,hs,hx,hmin,hmax⟩ := list_extremes hn
    by_cases near : x ≤ s+1
    · have p := canonical_center hlen hs (fun i hi => by
        have := hmin i hi
        have := hmax i hi
        omega)
      rw [partitionScore_perm hd p]
      exact (Carry.evenCount_score hd hk xs.sum).symm.le
    have gap : s+2 ≤ x := by omega
    have ps := List.perm_cons_erase hs
    have hx' : x ∈ xs.erase s := by
      have hv := ps.mem_iff.mp hx
      exact (List.mem_cons.mp hv).resolve_left (by omega)
    let mid := (xs.erase s).erase x
    have p : xs.Perm (s::x::mid) := ps.trans ((List.perm_cons_erase hx').cons s)
    have len : mid.length+2=d := by have e:=p.length_eq; simp only [List.length_cons] at e; omega
    have within : ∀ i ∈ mid, s ≤ i ∧ i ≤ x := by
      intro i hi
      have hmem := p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
      exact ⟨hmin i hmem,hmax i hmem⟩
    have hp' : 2 ≤ (positives (s::x::mid)).length := by
      have e := (p.filter (fun a => decide (0<a))).length_eq
      exact e ▸ hp
    have total := natSum_perm p
    rw [partitionScore_perm hd p,total]
    rcases step s x mid len gap within hp' (total ▸ hkn) with direct | go
    · exact direct
    have ny : ((s+1)::(x-1)::mid).sum = (s::x::mid).sum := by
      simp only [List.sum_cons]; omega
    have smaller := square_transfer s x mid gap
    have eqN := squareSum_perm p
    have down := ih (squareSum ((s+1)::(x-1)::mid)) (by omega) ((s+1)::(x-1)::mid)
      (by simpa only [List.length_cons] using len)
      (by simp [positives,show 0<x-1 by omega])
      (ny.symm ▸ (total ▸ hkn)) rfl
    exact go.trans (ny ▸ down)

end Dary.Root
