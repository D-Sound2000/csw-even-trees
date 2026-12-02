import Dary.LeafIncrement
import Dary.LeafInduction
import Dary.RootStarPayment
import Dary.RootTransfer

namespace Dary.Root.Star
open Dary.Profile Dary.Carry

private theorem elem_top_eq (xs : List Nat) :
    elem xs.length xs = xs.foldr (· * ·) 1 := by
  have hh := marks_top (xs.map (fun x => (1,x)))
  simpa [elem,List.map_map,Function.comp_def] using hh

private theorem marks_degree_zero (Q : Nat → Nat×Nat) (xs : List Nat)
    (h : ∀ n, (Q n).1 = n) : marks (xs.map Q) 0 = xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp [ih,h]

theorem score_star {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d)
    {xs : List Nat} (hlen : xs.length=d) :
    partitionScore d hd k xs = objective (evenCount d hd k) k xs := by
  unfold partitionScore objective elem
  congr 1
  rcases Nat.eq_or_lt_of_le hkd with rfl | hlt
  · have hp : 0<k := by omega
    simp only [Nat.div_self hp,Nat.mod_self,evenCount_one,marks_zero]
    have hh := marks_top (xs.map (fun x => (1,x)))
    rw [show (xs.map (fun x => ((1:Nat),x))).length=k by simp [hlen]] at hh
    simpa [List.map_map,Function.comp_def] using hh.symm
  · simp [Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt]

/-- Exact single-child increment even for the full star width k=d. -/
theorem star_increment {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d) (n : Nat) :
    let U := increment (evenCount d hd) k
    U n = U (n/d) + elem (k-1) (siblings d n) := by
  dsimp only
  rw [evenCount_increment hd hk]
  congr 1
  rcases Nat.eq_or_lt_of_le hkd with rfl | hlt
  · have hp : 0<k := by omega
    rw [Nat.div_self hp,Nat.mod_self,marks_cons_zero]
    simp only [increment,evenCount_one,Nat.add_sub_cancel_left,one_mul]
    rw [marks_degree_zero (h := by intro n; exact evenCount_one k _ n),
      ← siblings_length k n hp,elem_top_eq]
  · rw [Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt]
    have hh : k = (k-1)+1 := by omega
    rw [hh,marks_cons_succ]
    simp only [increment,Nat.zero_add,evenCount_empty,evenCount_one,Nat.sub_self,
      Nat.add_sub_cancel_left,zero_mul,one_mul,Nat.zero_add,Nat.add_sub_cancel]
    unfold elem
    congr 1
    apply congrArg (fun f : Nat → Nat×Nat => (siblings d n).map f)
    funext x
    simp [columnState]

/-- The exact increment recursion yields a uniform curvature bound on any
transfer interval all of whose indices satisfy n ≤ d*s. -/
theorem star_curvature {d j : Nat} (hd : 3 ≤ d) (hk : j+2 ≤ d)
    (s n : Nat) (hns : n ≤ d*s) :
    let U := increment (evenCount d (show 2 ≤ d by omega)) (j+2)
    U (n+1) ≤ U n + (d-2).choose j * s^j := by
  let hd2 : 2 ≤ d := by omega
  let U := increment (evenCount d hd2) (j+2)
  change U (n+1) ≤ U n + (d-2).choose j * s^j
  have form (v : Nat) : U v = U (v/d) + elem (j+1) (siblings d v) := by
    simpa [U] using star_increment hd2 (show 2 ≤ j+2 by omega) hk v
  rcases step_residue d n (by omega) with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · let q := n/d
    let r := n%d
    let tail := List.replicate (d-2-r) q ++ List.replicate r (q+1)
    have hlen : tail.length = d-2 := by
      simp only [tail,List.length_append,List.length_replicate]
      dsimp only [r]; omega
    have hs : ∀ y ∈ tail, y ≤ s := by
      intro y hy
      have hquot : q ≤ s := by
        have hh := Nat.div_le_div_right hns (c:=d)
        simpa [q,Nat.mul_div_cancel_left _ (by omega : 0<d)] using hh
      simp only [tail,List.mem_append,List.mem_replicate] at hy
      rcases hy with ⟨_,rfl⟩ | ⟨hn,rfl⟩
      · exact hquot
      · have hsum := Nat.mod_add_div n d
        by_contra hx
        have hqs : q=s := by omega
        change r+d*q = n at hsum
        rw [hqs] at hsum
        omega
    have hbefore : siblings d n = q :: tail := by
      change List.replicate (d-1-r) q ++ _ = _
      rw [show d-1-r=(d-2-r)+1 by dsimp [r]; omega,List.replicate_succ]
      rfl
    have hafter : (siblings d (n+1)).Perm ((q+1)::tail) := by
      unfold siblings
      rw [hq,hr,show d-1-(n%d+1)=d-2-n%d by omega,List.replicate_succ]
      exact perm_middle_nat _ _ _
    have hE := elem_upper j s tail hs
    rw [hlen] at hE
    rw [form (n+1),form n,hq,hbefore,elem_perm _ hafter]
    simp only [elem_cons,Nat.succ_mul]
    omega
  · have hr' : n%d=d-1 := by omega
    have hsib : siblings d n = siblings d (n+1) := by
      simp [siblings,hq,hr,hr']
    have hh := star_curvature hd hk s (n/d) (le_trans (Nat.div_le_self _ _) hns)
    change U (n/d+1) ≤ U (n/d) + (d-2).choose j*s^j at hh
    rw [form (n+1),form n,hq,hsib]
    omega
termination_by n
decreasing_by
  apply Nat.div_lt_self _ (by omega)
  by_contra h0
  have hn : n=0 := by omega
  simp [hn] at h
  omega

/-- Every padded vector of d nonnegative capacities satisfies the star score
bound. This includes vectors with at most one positive entry and widths
exceeding the entire host, as required by a smaller-total payment. -/
theorem star_vector {d j : Nat} (hd : 3 ≤ d) (hj : 1 ≤ j) (hkd : j+2 ≤ d)
    (xs : List Nat) (hlen : xs.length = d) :
    let F := evenCount d (show 2 ≤ d by omega) (j+2)
    objective F (j+2) xs ≤ F xs.sum := by
  let hd2 : 2 ≤ d := by omega
  let k := j+2
  let F := evenCount d hd2 k
  let U := increment (evenCount d hd2) k
  let S := objective F k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hf : ∀ t, F (t+1)=F t+U t := fun _ => (telescoped_increment _ _ _).symm
  have small (n e : Nat) (xs : List Nat) (hlen : xs.length=d) (hsum : xs.sum=n)
      (he : squareSum xs=e) : S xs ≤ F n := by
    induction n using Nat.strong_induction_on generalizing e xs with
    | h n prior =>
      induction e using Nat.strong_induction_on generalizing xs with
      | h e improve =>
        have hn : xs ≠ [] := by intro hh; simp [hh] at hlen; omega
        obtain ⟨s,x,hs,hx,hmin,hmax⟩ := list_extremes hn
        by_cases centered : x ≤ s+1
        · have pc := canonical_center hlen hs (fun i hi => by
            have := hmin i hi; have := hmax i hi; omega)
          have hscore := score_star hd2 hk hkd hlen
          have ev := evenCount_score hd2 hk xs.sum
          have hc : S xs = F xs.sum :=
            hscore.symm.trans ((partitionScore_perm hd2 pc).trans ev.symm)
          rw [hsum] at hc
          exact hc.le
        have gap : s+2 ≤ x := by omega
        let mid := (xs.erase s).erase x
        have ps := List.perm_cons_erase hs
        have hx' : x ∈ xs.erase s :=
          (List.mem_cons.mp (ps.mem_iff.mp hx)).resolve_left (by omega)
        have hp : xs.Perm (s::x::mid) := ps.trans ((List.perm_cons_erase hx').cons s)
        have len : mid.length+2=d := by have := hp.length_eq; simp at this; omega
        have hm : ∀ a ∈ mid, s ≤ a :=
          fun a ha => hmin a (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
        have htotal : (s::x::mid).sum=n := (natSum_perm hp).symm.trans hsum
        have seq := objective_perm (F:=F) (k:=k) hp
        change objective F k xs ≤ F n
        rw [seq]
        have he' := (squareSum_perm hp).symm.trans he
        by_cases better : S (s::x::mid) ≤ S ((s+1)::(x-1)::mid)
        · have sum' : ((s+1)::(x-1)::mid).sum = n := by
            simp only [List.sum_cons] at htotal ⊢
            omega
          have e' := square_transfer s x mid gap
          exact better.trans (improve _ (by omega) _ (by simpa only [List.length_cons] using len)
            sum' rfl)
        · have losing : S ((s+1)::(x-1)::mid) < S (s::x::mid) := Nat.lt_of_not_ge better
          have hy : (s::mid).sum < n := by simp only [List.sum_cons] at htotal ⊢; omega
          have ys : S (0::s::mid) ≤ F (s::mid).sum :=
            prior _ hy _ _ (by simpa only [List.length_cons] using len) (by simp) rfl
          have f0 : F 0=0 := evenCount_past _ _ (by omega)
          have hy' : objective F (j+2) (s::mid) ≤ F (s::mid).sum := by
            simpa [S,k,objective,f0] using ys
          obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' (show 1≤x by omega)
          subst x
          have loss : objective F (j+2) ((s+1)::v::mid) < objective F (j+2) (s::(v+1)::mid) := by
            simpa [S,k] using losing
          apply Nat.le_trans (objective_perm (F:=F) (k:=k) (List.Perm.swap _ _ mid)).le
          have hpmt := dominate_lost_transfer (d:=d) hf hd2 hj (by omega : s≤v) mid hm
            (evenCount_increment_mono_step hd2 v k)
            (fun t _ _ hds => by
              have hh := star_curvature hd hkd s t hds
              simpa only [U,k,show mid.length=d-2 by omega] using hh)
            loss hy' (evenCount_payment hd hk (v+1) (s::mid).sum)
          have total' : (v+1)+(s::mid).sum=n := by simp only [List.sum_cons] at htotal ⊢; omega
          rw [total'] at hpmt
          exact hpmt
  exact small _ _ xs hlen rfl rfl

theorem numeric_star {d k : Nat} (hd : 3 ≤ d) (hk : 3 ≤ k) (hkd : k ≤ d) :
    NumericAt d (show 2 ≤ d by omega) k := by
  intro xs hlen _ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤k by omega)
  rw [score_star (by omega) (by omega) hkd hlen]
  exact star_vector hd (by omega) hkd xs hlen

/-- All finite target stars, across every admissible bounded-degree host. -/
theorem finite_star_extremality {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d) :
    ColumnExtremality d hd (evenTree d k hd hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k; intro t ht; simp [sourceColumn,positive_leaves ht]
    by_cases h2 : k=2
    · subst k; intro t ht
      rw [sourceColumn_positive _ _ _ _ (positive_leaves ht)]
      exact (extremality_two hd (positive_leaves ht) t ht rfl).le
    apply column_of_evenJoins hd hk
    · intro j hj hjk
      exact ih _ hjk hj (le_trans hjk.le hkd)
    · exact evenJoins_of_numericAt hd (by omega) (numeric_star (by omega) (by omega) hkd)

end Dary.Root.Star
