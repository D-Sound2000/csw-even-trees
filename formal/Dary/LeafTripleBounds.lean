import Dary.LeafTripleMoments

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

private theorem alpha_small {d : Nat} (hd : 3≤d) : alpha d ≤ 1/2 := by
  have h : (0:ℚ)<2*((d:ℚ)+1) := by positivity
  apply (div_le_iff₀ h).mpr
  linarith

private theorem consecutive_nonnegative (r : Nat) : 0 ≤ (r:ℚ)*((r:ℚ)-1) := by
  cases r with
  | zero => norm_num
  | succ r => simp; positivity

theorem tripleU_bounds {d : Nat} (hd : 3≤d) (n : Nat) :
    alpha d*n*((n:ℚ)-1) ≤ tripleU d (by omega) n ∧
    tripleU d (by omega) n ≤ alpha d*n*((n:ℚ)+2) := by
  by_cases hn : n=0
  · subst n
    simp [tripleU,increment,evenCount_past d (show 2≤d by omega) (k:=3) (n:=0) (by decide),
      evenCount_past d (show 2≤d by omega) (k:=3) (n:=1) (by decide)]
  let q := n/d
  let r := n%d
  let Q : ℚ := q
  let R : ℚ := r
  let D : ℚ := d
  let A := alpha d
  let N : ℚ := n
  let L := tripleU d (show 2≤d by omega)
  have ih := tripleU_bounds hd q
  change A*Q*(Q-1) ≤ L q ∧ L q ≤ A*Q*(Q+2) at ih
  have hc := triple_increment hd n
  change 2*L n = 2*L q + (D-1)*(D-2)*Q^2 + 2*(D-2)*R*Q + R*(R-1) at hc
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hD : 3≤D := by dsimp only [D]; exact_mod_cast hd
  have hR : R+1≤D := by dsimp only [R,D]; exact_mod_cast (show r+1≤d from hr)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hN : N=D*Q+R := by
    have hnat : n=d*q+r := by rw [Nat.add_comm]; exact (Nat.mod_add_div n d).symm
    dsimp only [N,D,Q,R]
    exact_mod_cast hnat
  have hA : 0<A := alpha_pos hd
  have hhalf : A≤1/2 := alpha_small hd
  have hprod : 0≤R*(R-1) := consecutive_nonnegative r
  let addend := ((D-1)*(D-2)*Q^2 + 2*(D-2)*R*Q + R*(R-1))/2
  have he : L n=L q+addend := by dsimp [addend]; linarith only [hc]
  have hden : (D+1)≠0 := by linarith
  have lower : A*Q*(Q-1)+addend = A*N*(N-1)+ A*(D-1+2*R)*Q +(1/2-A)*(R*(R-1)) := by
    rw [hN]; dsimp only [A,alpha,addend,D] at *
    field_simp [hden] <;> ring1
  have upper : A*Q*(Q+2)+addend +
      (2*A*(D-1-R)*Q + 3*R*(D-1-R)/(2*(D+1))) = A*N*(N+2) := by
    rw [hN]; dsimp only [A,alpha,addend,D] at *
    field_simp [hden] <;> ring1
  have lowpos := mul_nonneg (mul_nonneg hA.le (show 0≤D-1+2*R by linarith)) hQ
  have lp := mul_nonneg (sub_nonneg.mpr hhalf) hprod
  have rp := mul_nonneg (mul_nonneg (show 0≤2*A by linarith) (show 0≤D-1-R by linarith)) hQ
  have rq := div_nonneg (mul_nonneg (show 0≤3*R by linarith) (show 0≤D-1-R by linarith))
    (show 0≤2*(D+1) by linarith)
  change A*N*(N-1) ≤ L n ∧ L n ≤ A*N*(N+2)
  constructor <;> linarith only [ih.1,ih.2,he,lower,upper,lowpos,lp,rp,rq]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem tripleB_lower {d : Nat} (hd : 3≤d) (n : Nat) :
    alpha d*n*((n:ℚ)-1)*((n:ℚ)-2)/3 ≤ tripleB d (by omega) n := by
  induction n with
  | zero => simp [tripleB,evenCount_past d (show 2≤d by omega) (by decide : 0<3)]
  | succ n ih =>
    have h := (tripleU_bounds hd n).1
    rw [triple_step hd n, Nat.cast_succ]
    nlinarith only [ih,h]

theorem tripleB_upper {d : Nat} (hd : 3≤d) (n : Nat) :
    tripleB d (by omega) n ≤ alpha d*((n:ℚ)^3-(n:ℚ))/3 := by
  by_cases hsmall : n≤1
  · have he := evenCount_past d (show 2≤d by omega) (show n<3 by omega)
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> simp [tripleB,he]
  let hd2 : 2≤d := by omega
  let q := n/d
  let r := n%d
  let Q : ℚ := q
  let R : ℚ := r
  let D : ℚ := d
  let A := alpha d
  let B := tripleB d hd2
  let ub := fun z : ℚ => A*(z^3-z)/3
  have hr : r<d := Nat.mod_lt _ (by omega)
  have hrq : R≤D := by dsimp only [R,D]; exact_mod_cast hr.le
  have hq : q<n := Nat.div_lt_self (by omega) (by omega)
  have hq' : q+1<n := by
    have h := Nat.div_mul_le_self n d
    have h₁ := Nat.mul_le_mul_left q hd
    change q*d≤n at h
    omega
  have bq : B q ≤ ub Q := tripleB_upper hd q
  have bq' : B (q+1) ≤ ub (Q+1) := by simpa only [Q,Nat.cast_add,Nat.cast_one] using tripleB_upper hd (q+1)
  let xs := capacities d n
  have hcase : evenCount d hd2 3 n = Star.objective (evenCount d hd2 3) 3 xs :=
    (evenCount_score hd2 (show 2≤3 by decide) n).trans
      (Star.score_star hd2 (by decide) hd (capacities_length d n (by omega)))
  have eu := (balanced_moment_eqs d r q hr.le).2
  change 6*(Star.elem 3 xs:ℚ) = D*(D-1)*(D-2)*Q^3+3*(D-1)*(D-2)*R*Q^2+
    3*(D-2)*R*(R-1)*Q+R*(R-1)*(R-2) at eu
  have hsum : evenCount d hd2 3 n = (d-r)*evenCount d hd2 3 q+
      r*evenCount d hd2 3 (q+1) +Star.elem 3 xs := by
    simpa [Star.objective,xs,capacities,q,r,Dary.natSum_append,List.sum_replicate_nat] using hcase
  have he := congrArg (fun t : Nat => (t:ℚ)) hsum
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr.le] at he
  change B n = (D-R)*B q+R*B (q+1)+(Star.elem 3 xs:ℚ) at he
  have fac := alpha_den hd
  have hn : (n:ℚ)=D*Q+R := by
    have hnat : n=d*q+r := by rw [Nat.add_comm]; exact (Nat.mod_add_div n d).symm
    dsimp only [D,Q,R]
    exact_mod_cast hnat
  have hD : 3≤D := by dsimp only [D]; exact_mod_cast hd
  have hden : D+1≠0 := by linarith
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hR0 : 0≤R := by dsimp [R]; positivity
  let E := (D*(D-1)*(D-2)*Q^3+3*(D-1)*(D-2)*R*Q^2+
    3*(D-2)*R*(R-1)*Q+R*(R-1)*(R-2))/6
  have hE : (Star.elem 3 xs:ℚ)=E := by dsimp [E]; linarith only [eu]
  have comb : (D-R)*ub Q+R*ub (Q+1)+E +
      ((D-R)*((D-2)*Q*R+R*(R-1)))/(2*(D+1))=ub (D*Q+R) := by
    dsimp only [ub,A,alpha,D,E] at *
    field_simp [hden] <;> ring1
  have corr := div_nonneg (mul_nonneg (sub_nonneg.mpr hrq)
    (add_nonneg (mul_nonneg (mul_nonneg (show 0≤D-2 by linarith) hQ) hR0) (consecutive_nonnegative r)))
    (show 0≤2*(D+1) by linarith)
  have h1 := mul_le_mul_of_nonneg_left bq (sub_nonneg.mpr hrq)
  have h2 := mul_le_mul_of_nonneg_left bq' hR0
  change B n ≤ ub (n:ℚ)
  rw [hn]
  linarith only [he,hE,comb,corr,h1,h2]
termination_by n
decreasing_by all_goals assumption

end Dary.Root.Triple
