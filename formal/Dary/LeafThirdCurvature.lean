import Dary.LeafThirdEnvelope

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

private theorem floor_shrink (q s : Nat) (hs : q+1≤s) :
    3*((q+2)/3+1)≤2*(s+1) := by omega

private theorem statePos {d : Nat} (hd : 2≤d) (n : Nat) : PositiveRow (state d hd n) := by
  change 0≤(evenCount d hd 2 n:ℚ) ∧ 0≤(evenCount d hd 3 n:ℚ)
  constructor <;> positivity

private theorem derivPos {d : Nat} (hd : 2≤d) (n : Nat) : PositiveRow (deriv d hd n) := by
  change 0≤(n:ℚ) ∧ 0≤(increment (evenCount d hd) 3 n :ℚ)
  constructor <;> positivity

private theorem row_cap {d : Nat} (hd : 3≤d) (xs : List Nat) (H : ℚ) (h : ∀ t ∈ xs, (t:ℚ)≤H) :
    List.Forall₂ rowLE (xs.map (state d (by omega))) (List.replicate xs.length (stateMax (alpha d) H)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ]
    exact .cons (state_upper hd a (h _ (by simp))) (ih (fun t ht => h t (by simp [ht])))

private theorem inc_cross {d : Nat} (hd : 2≤d) (q : Nat) (xs : List RRow) (b : Nat) :
    rationalMarks (deriv d hd q :: state d hd (q+1) :: xs) b =
      rationalMarks (deriv d hd q :: state d hd q :: xs) b +
      rationalMarks (deriv d hd q :: deriv d hd q :: xs) b := by
  rw [perm_coeff (List.Perm.swap _ _ xs),state_inc,add_head,
    perm_coeff (List.Perm.swap (state d hd q) (deriv d hd q) xs)]

/-- An envelope for the second difference of every target in the third block.
The bound holds for any integer upper estimate s on the ceiling of n/d. -/
theorem target_curvature_general {d b : Nat} (hd : 3≤d) (hb : 1≤b) (bd : b≤d) (n s : Nat) (hs : n≤d*s) :
    let U := targetU d (show 2≤d by omega) b
    U (n+1)-U n ≤ envelope (alpha d) ((s:ℚ)+1) (d-2) b := by
  let hd2 : 2≤d := by omega
  let U := targetU d hd2 b
  let A := alpha d
  let H := (s:ℚ)+1
  let q:=n/d
  let r:=n%d
  let L := state d hd2
  let D := deriv d hd2
  have hA := (alpha_pos (show 3≤d by omega)).le
  have hH : 0≤H := by dsimp [H]; positivity
  have form t : U t=U (t/d)+rationalMarks (D (t/d)::(siblings d t).map L) b :=
    increment_closed hd2 bd t
  have hq0 : q≤s := by
    have hh := Nat.div_le_div_right hs (c:=d)
    simpa [q,Nat.mul_div_cancel_left _ (by omega : 0<d)] using hh
  change U (n+1)-U n ≤ envelope A H (d-2) b
  rcases step_residue d n (by omega) with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · let tail := List.replicate (d-2-r) q ++ List.replicate r (q+1)
    have len : tail.length=d-2 := by simp only [tail,List.length_append,List.length_replicate]; dsimp [r]; omega
    have ht : ∀ v ∈ tail, v≤s := by
      intro v hv
      simp only [tail,List.mem_append,List.mem_replicate] at hv
      rcases hv with ⟨_,rfl⟩ | ⟨hr,rfl⟩
      · exact hq0
      · rcases Nat.eq_or_lt_of_le hq0 with eq | lt
        · have he : r+d*q=n := Nat.mod_add_div n d
          rw [eq] at he
          omega
        · exact lt
    have ea : siblings d n=q::tail := by
      change List.replicate (d-1-r) q++_=_
      rw [show d-1-r=(d-2-r)+1 by dsimp [r];omega,List.replicate_succ]
      rfl
    have eb : (siblings d (n+1)).Perm ((q+1)::tail) := by
      unfold siblings
      rw [hq,hr,show d-1-(n%d+1)=d-2-n%d by omega,List.replicate_succ]
      exact perm_middle_nat _ _ _
    have ht' := row_cap (d:=d) (by omega) tail H (fun v hv => by
      have vv : (v:ℚ)≤s := by exact_mod_cast ht v hv
      dsimp [H]; linarith)
    rw [len] at ht'
    have derivbd := deriv_upper (d:=d) (by omega) q (H:=H) (by dsimp [H]; exact_mod_cast Nat.add_le_add_right hq0 1)
    have cmp := mono_coeff (.cons derivbd (.cons derivbd ht')) (by
      intro t ht
      simp only [List.mem_cons,List.mem_map] at ht
      rcases ht with rfl | rfl | ⟨v,_,rfl⟩
      · exact derivPos _ _
      · exact derivPos _ _
      · exact statePos _ _) b
    rw [form (n+1),form n,hq,ea,perm_coeff ((eb.map L).cons (D (n/d))) b]
    simp only [List.map_cons]
    change _+rationalMarks (D q::L (q+1)::_) b - (_+rationalMarks (D q::L q::_) b) ≤ _
    rw [inc_cross]
    dsimp only [A,L,D,envelope] at *
    linarith only [cmp]
  · have hsum : r+d*q=n := Nat.mod_add_div n d
    have hr' : r=d-1 := by dsimp [r];omega
    have ha : q+1≤s := by
      rcases Nat.eq_or_lt_of_le hq0 with eq | lt
      · rw [eq] at hsum
        omega
      · exact lt
    let a:=q+1
    have ea : siblings d n=List.replicate (d-1) a := by simp [siblings,show n%d=d-1 from hr',a,q]
    have eb : siblings d (n+1)=List.replicate (d-1) a := by simp [siblings,hq,hr,a,q]
    have inner : U (q+1)-U q ≤ (1/9)*envelope A H (d-2) b := by
      by_cases hz : q≤3
      · have he (i : Nat) (hi : i≤5) : evenCount d hd2 (2*d+b) i=0 :=
          evenCount_past _ _ (by omega)
        have ut : U q=0 ∧ U (q+1)=0 := by
          simp [U,targetU,increment,he q (by omega),he (q+1) (by omega),he (q+1+1) (by omega)]
        rw [ut.1,ut.2]
        have nonneg := env_nonnegative hA hH (d-2) b
        dsimp only [A]; linarith only [nonneg]
      let v := (q+2)/3
      have hrem := Nat.mod_add_div (q+2) 3
      have hre := Nat.mod_lt (q+2) (by decide : 0<3)
      have hv : q≤d*v := by
        have hh := Nat.mul_le_mul_right v (show 3≤d by omega)
        change (q+2)%3+3*v=q+2 at hrem
        omega
      have ih := target_curvature_general hd hb bd q v hv
      change U (q+1)-U q≤envelope A ((v:ℚ)+1) (d-2) b at ih
      apply ih.trans
      by_cases dsmall : d=3
      · have hm : d-2=1 := by omega
        rw [hm]
        apply shrink_half hA (by positivity) hH
        have hn : 2*(v+1)≤s+1 := by dsimp [v]; omega
        dsimp only [H]
        exact_mod_cast hn
      apply shrink hA (by positivity) hH _ (by omega)
      change 3*((v:ℚ)+1)≤2*((s:ℚ)+1)
      simpa only [v, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        (show (3:ℚ)*(((q+2)/3:Nat)+1)≤2*((s:ℚ)+1) by exact_mod_cast floor_shrink q s ha)
    have split := form (n+1)
    have prior := form n
    rw [hq,eb,List.map_replicate] at split
    rw [ea,List.map_replicate] at prior
    change U (n+1)=U (q+1)+rationalMarks (deriv d hd2 (q+1)::_) b at split
    rw [deriv_inc,add_head] at split
    have hlen : d-1=(d-2)+1 := by omega
    let tail := List.replicate (d-2) (stateMax A H)
    have hpos : ∀ x∈tail, PositiveRow x := by
      intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact value_pos A H hA hH
    have budget := carry_budget (d:=d) hd q (H:=H) (by
      dsimp [H]; exact_mod_cast (show q+2≤s+1 by omega)) tail hpos b
    have bdL := state_upper (d:=d) (by omega) a (H:=H) (by
      dsimp [H]; exact_mod_cast (show a≤s+1 by omega))
    have sameAcc : rowLE (accel d hd2 q) (accel d hd2 q) := ⟨le_rfl,le_rfl⟩
    have sameL : rowLE (state d hd2 a) (state d hd2 a) := ⟨le_rfl,le_rfl⟩
    have cmp := mono_coeff (.cons sameAcc (.cons sameL (replicate_forall₂ (R:=rowLE) (d-2) bdL)))
      (by intro z hz
          simp only [List.mem_cons,List.mem_replicate] at hz
          rcases hz with rfl | rfl | ⟨_,rfl⟩
          · exact ⟨by norm_num [accel],tripleW_nonnegative _ _⟩
          · exact statePos _ _
          · exact statePos _ _) b
    have hinc : U (n+1)-U n = U (q+1)-U q+
        rationalMarks (accel d hd2 q :: state d hd2 a :: List.replicate (d-2) (state d hd2 a)) b := by
      rw [hlen,List.replicate_succ] at split prior
      change U n = U q + rationalMarks (deriv d hd2 q :: state d hd2 a :: _) b at prior
      linarith only [prior,split]
    rw [hinc]
    change _ ≤ (8/9)*envelope A H (d-2) b at budget
    change _ ≤ rationalMarks (accel d hd2 q::state d hd2 a::tail) b at cmp
    change rationalMarks (accel d hd2 q::state d hd2 a::tail) b ≤ _ at budget
    linarith only [inner,cmp,budget]
termination_by n
decreasing_by
  apply Nat.div_lt_self _ (by omega)
  exact lt_of_lt_of_le (show 0<q by omega) (Nat.div_le_self n d)

theorem target_curvature {d b : Nat} (hd : 4≤d) (hb : 1≤b) (bd : b≤d) (n s : Nat) (hs : n≤d*s) :
    let U := targetU d (show 2≤d by omega) b
    U (n+1)-U n ≤ envelope (alpha d) ((s:ℚ)+1) (d-2) b :=
  target_curvature_general (by omega) hb bd n s hs

end Dary.Root.Triple
