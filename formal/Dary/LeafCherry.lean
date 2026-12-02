import Dary.LeafStar
import Dary.RootDirectLow

namespace Dary.Root.Cherry
open Dary.Profile Dary.Carry DirectLow

def row (n : Nat) : Nat×Nat := (n,n.choose 2)
def delta (n : Nat) : Nat×Nat := (1,n)
def second : Nat×Nat := (0,1)

theorem choose_secant (n : Nat) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (n+1).choose 2 = n + n.choose 2 := by simp [Nat.choose_succ_succ]
    rw [h]
    nlinarith only [ih]

private theorem choose_mono {s t : Nat} (h : s≤t) : s.choose 2 ≤ t.choose 2 := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => simp [Nat.choose_succ_succ]; omega

theorem scores {d k : Nat} (hd : 2≤d) (hlo : d≤k) (hhi : k≤2*d)
    {xs : List Nat} (hl : xs.length=d) :
    partitionScore d hd k xs =
      (xs.map (evenCount d hd k)).sum + marks (xs.map row) (k-d) := by
  unfold partitionScore
  congr 1
  by_cases he : k=2*d
  · subst k
    have hp : 0<d := by omega
    have r0 : (2*d)%d=0 := by simp
    have q2 : 2*d/d=2 := Nat.mul_div_cancel _ hp
    rw [q2,r0, marks_zero,show 2*d-d=d by omega]
    have hh := marks_top (xs.map row)
    rw [show (xs.map row).length=d by simp [hl]] at hh
    simpa [row,List.map_map,Function.comp_def,evenCount_pair] using hh.symm
  · have hh : k=d*1+(k-d) := by rw [Nat.mul_one]; omega
    have qr := quotient_remainder d 1 (k-d) (by omega) (by omega)
    rw [← hh] at qr
    simp [qr.1,qr.2,row,evenCount_pair]
    rfl

theorem increment_formula {d k : Nat} (hd : 2≤d) (hlo : d≤k) (hhi : k≤2*d) (n : Nat) :
    let U := increment (evenCount d hd) k
    U n = U (n/d) + marks (delta (n/d) :: (siblings d n).map row) (k-d) := by
  dsimp only
  rw [evenCount_increment hd (by omega)]
  congr 1
  by_cases he : k=2*d
  · subst k
    have hp : 0<d := by omega
    have q2 : 2*d/d=2 := Nat.mul_div_cancel _ hp
    rw [q2,show 2*d%d=0 by simp,marks_zero,show 2*d-d=d by omega]
    have hh := marks_top (delta (n/d)::(siblings d n).map row)
    rw [show (delta (n/d)::(siblings d n).map row).length=d by simp [siblings_length d n hp]; omega] at hh
    simpa [row,delta,List.map_map,Function.comp_def,increment_two,evenCount_pair,columnState]
      using hh.symm
  · have hh : k=d*1+(k-d) := by rw [Nat.mul_one]; omega
    have qr := quotient_remainder d 1 (k-d) (by omega) (by omega)
    rw [← hh] at qr
    simp only [qr.1,qr.2,show 1+1=2 by decide,increment_two]
    have hm : columnState (evenCount d hd) 1 = row := by
      funext u
      simp [columnState,row,evenCount_pair]
    rw [hm]
    simp [delta,increment]

private theorem head_distribute (a b : Nat×Nat) (tail : List (Nat×Nat)) (r : Nat) :
    marks ((a.1+b.1,a.2+b.2)::tail) r = marks (a::tail) r + marks (b::tail) r := by
  cases r <;> simp <;> ring1

private theorem row_inc (q : Nat) : row (q+1) = ((row q).1+(delta q).1,(row q).2+(delta q).2) := by
  simp [row,delta,Nat.choose_succ_succ,Nat.add_comm]

private theorem delta_inc (q : Nat) : delta (q+1) = ((delta q).1+second.1,(delta q).2+second.2) := rfl

private theorem after_step (a : Nat×Nat) (q : Nat) (tail : List (Nat×Nat)) (r : Nat) :
    marks (a::row (q+1)::tail) r =
    marks (a::row q::tail) r + marks (a::delta q::tail) r := by
  rw [marks_perm (List.Perm.swap _ _ tail),row_inc,head_distribute]
  rw [marks_perm (List.Perm.swap (row q) a tail),marks_perm (List.Perm.swap (delta q) a tail)]

private theorem row_mono {s t : Nat} (h : s≤t) : (row s).1 ≤ (row t).1 ∧ (row s).2 ≤ (row t).2 :=
  ⟨h,choose_mono h⟩

private theorem mark_upper {xs : List Nat} {s : Nat}
    (h : ∀ u ∈ xs, u≤s) : List.Forall₂ (fun x y : Nat×Nat => x.1≤y.1 ∧ x.2≤y.2)
      (xs.map row) (List.replicate xs.length (row s)) := by
  induction xs with
  | nil => exact .nil
  | cons u xs ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ]
    exact .cons (row_mono (h _ (by simp))) (ih (fun a ha => h a (by simp [ha])))

private theorem carry_left (v a : Nat) (hv : 2*v ≤ a) (tail : List (Nat×Nat)) (r : Nat) :
    marks (delta v::delta v::tail) r + marks (second::row a::tail) r ≤
      marks (delta a::delta a::tail) r := by
  have hc := choose_secant a
  have h0 : 2*v+a ≤ 2*a := by omega
  have h2 : v*v + a.choose 2 ≤ a*a := by
    have hm := Nat.mul_le_mul hv hv
    nlinarith only [hc,hm]
  cases r with
  | zero => simp [delta,second,row]
  | succ r =>
    cases r with
    | zero =>
      have hh := Nat.mul_le_mul_right (marks tail 0) h0
      simp only [delta,second,row,marks_cons_succ,marks_cons_zero,one_mul,zero_mul,
        zero_add,Nat.mul_add,Nat.add_mul,Nat.succ_mul] at *
      omega
    | succ r =>
      have hh := Nat.mul_le_mul_right (marks tail (r+1)) h0
      have hi := Nat.mul_le_mul_right (marks tail r) h2
      simp only [delta,second,row,marks_cons_succ,marks_cons_zero,one_mul,zero_mul,
        zero_add,Nat.mul_add,Nat.add_mul,Nat.succ_mul,Nat.mul_assoc] at *
      omega

/-- Bound the forward curvature using separate bounds for the sibling sizes
and for the differentiated low slot, so the near transfer also covers the
floor/ceiling transition next to a multiple of d. -/
theorem curvature {d k : Nat} (hd : 3≤d) (hlo : d≤k) (hhi : k≤2*d)
    (n s p : Nat) (hns : n≤d*s) (hnp : (n+1)/d≤p) :
    let U := increment (evenCount d (show 2≤d by omega)) k
    U (n+1) ≤ U n + marks (delta p::delta p::List.replicate (d-2) (row s)) (k-d) := by
  let hd2 : 2≤d := by omega
  let U := increment (evenCount d hd2) k
  let r := k-d
  change U (n+1) ≤ U n + marks _ r
  let q := n/d
  let b := n%d
  have form (t : Nat) : U t = U (t/d)+marks (delta (t/d)::(siblings d t).map row) r :=
    increment_formula hd2 hlo hhi t
  have hquot : q ≤ s := by
    have hh := Nat.div_le_div_right hns (c:=d)
    simpa [q,Nat.mul_div_cancel_left _ (by omega : 0<d)] using hh
  have hqp : q ≤ p := (Nat.div_le_div_right (show n≤n+1 by omega)).trans hnp
  rcases step_residue d n (by omega) with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · let tail := List.replicate (d-2-b) q ++ List.replicate b (q+1)
    have hlen : tail.length = d-2 := by
      simp only [tail,List.length_append,List.length_replicate]; dsimp only [b]; omega
    have hbounds : ∀ a ∈ tail, a≤s := by
      intro a ha
      simp only [tail,List.mem_append,List.mem_replicate] at ha
      rcases ha with ⟨_,rfl⟩ | ⟨hn,rfl⟩
      · exact hquot
      · have hsum := Nat.mod_add_div n d
        by_contra hx
        have hqs : q=s := by omega
        change b+d*q = n at hsum
        rw [hqs] at hsum
        omega
    have before : siblings d n = q::tail := by
      change List.replicate (d-1-b) q ++ _ = _
      rw [show d-1-b=(d-2-b)+1 by dsimp [b]; omega,List.replicate_succ]
      rfl
    have after : (siblings d (n+1)).Perm ((q+1)::tail) := by
      unfold siblings
      rw [hq,hr,show d-1-(n%d+1)=d-2-n%d by omega,List.replicate_succ]
      exact perm_middle_nat _ _ _
    have tailbound := mark_upper hbounds
    rw [hlen] at tailbound
    have dq : (delta q).1≤(delta p).1 ∧ (delta q).2≤(delta p).2 := ⟨le_rfl,hqp⟩
    have gain := marks_monotone (.cons (show (delta q).1 ≤ (delta p).1 ∧ (delta q).2 ≤ (delta p).2
      from ⟨le_rfl,hqp⟩) (.cons dq tailbound)) r
    rw [form (n+1),form n,hq,before,marks_perm ((after.map row).cons (delta (n/d))) r]
    simp only [List.map_cons,after_step]
    dsimp only [q] at gain ⊢
    omega
  · have hr' : b=d-1 := by dsimp [b]; omega
    have hsum : b+d*q=n := Nat.mod_add_div n d
    have hap : q+1≤p := by simpa only [q,hq] using hnp
    have has : q+1≤s := by
      rcases Nat.eq_or_lt_of_le hquot with he | ht
      · rw [he] at hsum
        omega
      · exact ht
    let a := q+1
    let v := a/2
    have hhalf : 2*v ≤ a := Nat.mul_div_le a 2
    have hhalf' : a ≤ 2*v+1 := by have := Nat.mod_add_div a 2; dsimp [v]; omega
    have hv0 : q≤d*v := by
      have hmul := Nat.mul_le_mul_right v (show 3≤d by omega)
      dsimp [a] at hhalf'
      omega
    have hv1 : (q+1)/d ≤ v := by
      apply (Nat.lt_succ_iff).mp
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr
      rw [Nat.succ_mul]
      rw [Nat.mul_comm v d]
      omega
    have low := curvature hd hlo hhi q v v hv0 hv1
    change U (q+1) ≤ U q + marks (delta v::delta v::List.replicate (d-2) (row v)) r at low
    have hm := replicate_forall₂ (R := fun x y : Nat×Nat => x.1≤y.1 ∧ x.2≤y.2) (d-2) (row_mono (show v≤a by omega))
    have budget := carry_left v a hhalf (List.replicate (d-2) (row a)) r
    have da : (delta a).1≤(delta p).1 ∧ (delta a).2≤(delta p).2 := ⟨le_rfl,hap⟩
    have hbig := marks_monotone (.cons (show (delta a).1 ≤ (delta p).1 ∧ (delta a).2 ≤ (delta p).2
      from ⟨le_rfl,hap⟩) (.cons da (replicate_forall₂ (d-2) (row_mono has)))) r
    have hprior : marks (delta v::delta v::List.replicate (d-2) (row v)) r ≤
        marks (delta v::delta v::List.replicate (d-2) (row a)) r :=
      marks_monotone (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ hm)) r
    have hsib : siblings d n = List.replicate (d-1) a := by
      simp [siblings,show n%d=d-1 from hr',a,q]
    have hsib' : siblings d (n+1) = List.replicate (d-1) a := by simp [siblings,hq,hr,a,q]
    rw [form (n+1),form n,hq,hsib,hsib']
    simp only [List.map_replicate]
    change U (q+1)+marks (delta (q+1)::_) r ≤ U q+marks (delta q::_) r+_
    rw [delta_inc,head_distribute]
    have hlen : d-1 = (d-2)+1 := by omega
    rw [hlen,List.replicate_succ]
    dsimp only [a] at budget hprior hbig ⊢
    omega
termination_by n
decreasing_by
  apply Nat.div_lt_self _ (by omega)
  by_contra h0
  have hn : n=0 := by omega
  simp [hn] at h
  omega

end Dary.Root.Cherry
