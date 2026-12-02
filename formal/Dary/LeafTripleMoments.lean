import Dary.LeafCherryTransfer
import Dary.CarryAmplify

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def alpha (d : Nat) : ℚ := ((d:ℚ)-2)/(2*((d:ℚ)+1))
def beta (d : Nat) : ℚ := ((d:ℚ)-2)/(d:ℚ)

/-- Rational power sums of a list of child capacities. -/
def moment (xs : List Nat) (j : Nat) : ℚ := (xs.map (fun n : Nat => (n:ℚ)^j)).sum

private theorem mom_cons (a : Nat) (xs : List Nat) (j : Nat) :
    moment (a::xs) j = (a:ℚ)^j + moment xs j := rfl

private theorem sum_append_rat (xs ys : List ℚ) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons y xs ih => simp [ih,add_assoc]

private theorem sum_replicate_rat (a : ℚ) (n : Nat) : (List.replicate n a).sum=(n:ℚ)*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.cast_succ]; ring1

theorem moments_three (xs : List Nat) :
    (Star.elem 1 xs : ℚ) = moment xs 1 ∧
    2*(Star.elem 2 xs:ℚ)+moment xs 2 = (moment xs 1)^2 ∧
    6*(Star.elem 3 xs:ℚ)+3*(moment xs 1)*(moment xs 2) =
      (moment xs 1)^3+2*moment xs 3 := by
  induction xs with
  | nil => norm_num [moment]
  | cons a xs ih =>
    simp only [Star.elem_cons,Star.elem_zero,mul_one,mom_cons,Nat.cast_add,Nat.cast_mul,pow_one]
    rw [ih.1]
    constructor
    · ring1
    constructor
    · nlinarith only [ih.2.1]
    · nlinarith only [ih.2.2,congrArg (fun t : ℚ => 3*(a:ℚ)*t) ih.2.1]

theorem moments_balanced (q r D : Nat) (hr : r≤D) (t : Nat) :
    moment (List.replicate (D-r) q ++ List.replicate r (q+1)) t =
      ((D:ℚ)-r)*(q:ℚ)^t + (r:ℚ)*((q:ℚ)+1)^t := by
  simp only [moment,List.map_append,List.map_replicate,sum_append_rat,sum_replicate_rat,Nat.cast_sub hr,
    Nat.cast_add,Nat.cast_one]

theorem alpha_pos {d : Nat} (hd : 3≤d) : 0<alpha d := by
  have hd' : (3:ℚ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by positivity)

theorem alpha_den {d : Nat} (hd : 3≤d) : alpha d * (2*((d:ℚ)+1)) = (d:ℚ)-2 :=
  div_mul_cancel₀ _ (by positivity)

theorem beta_den {d : Nat} (hd : 3≤d) : beta d * d = (d:ℚ)-2 := by
  have hh : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
  exact div_mul_cancel₀ _ hh.ne'

theorem ratio_bound {d : Nat} (hd : 4≤d) : beta d ≤ (5/2)*alpha d := by
  have hD : (4:ℚ)≤d := by exact_mod_cast hd
  have hpos : (0:ℚ)<d := by linarith
  by_contra! no
  have bad := mul_lt_mul_of_pos_right no hpos
  rw [beta_den (by omega)] at bad
  have ha := alpha_den (show 3≤d by omega)
  have hl := mul_nonneg (alpha_pos (show 3≤d by omega)).le (show 0≤(d:ℚ)-4 by linarith)
  nlinarith only [ha,hl,bad]

theorem balanced_moment_eqs (D r q : Nat) (hr : r≤D) :
    let xs := List.replicate (D-r) q ++ List.replicate r (q+1)
    let Q : ℚ := q
    let R : ℚ := r
    let N : ℚ := D
    2*(Star.elem 2 xs:ℚ) = N*(N-1)*Q^2 + 2*(N-1)*R*Q + R*(R-1) ∧
    6*(Star.elem 3 xs:ℚ) =
      N*(N-1)*(N-2)*Q^3 + 3*(N-1)*(N-2)*R*Q^2 +
      3*(N-2)*R*(R-1)*Q + R*(R-1)*(R-2) := by
  dsimp only
  have hh := moments_three (List.replicate (D-r) q ++ List.replicate r (q+1))
  simp only [moments_balanced q r D hr] at hh
  constructor
  · nlinarith only [hh.2.1]
  · nlinarith only [hh.2.2]

def tripleU (d : Nat) (hd : 2≤d) (n : Nat) : ℚ :=
  (increment (evenCount d hd) 3 n : Nat)

def tripleB (d : Nat) (hd : 2≤d) (n : Nat) : ℚ := (evenCount d hd 3 n : Nat)

theorem triple_step {d : Nat} (hd : 3≤d) (n : Nat) :
    tripleB d (by omega) (n+1) = tripleB d (by omega) n+tripleU d (by omega) n := by
  have h := telescoped_increment (d:=d) (by omega) 3 n
  unfold tripleB tripleU
  exact_mod_cast h.symm

theorem triple_increment {d : Nat} (hd : 3≤d) (n : Nat) :
    let Q : ℚ := (n/d : Nat)
    let R : ℚ := (n%d : Nat)
    let N : ℚ := d
    2 * tripleU d (by omega) n =
      2 * tripleU d (by omega) (n/d) + (N-1)*(N-2)*Q^2 + 2*(N-2)*R*Q + R*(R-1) := by
  dsimp only
  have hr := Nat.mod_lt n (show 0<d by omega)
  have hs := (balanced_moment_eqs (d-1) (n%d) (n/d) (by omega)).1
  have hf := Star.star_increment (d:=d) (by omega) (show 2≤3 by decide) hd n
  change increment (evenCount d _) 3 n =
    increment (evenCount d _) 3 (n/d) + Star.elem 2 (siblings d n) at hf
  unfold tripleU
  rw [hf,Nat.cast_add]
  change 2*(Star.elem 2 (siblings d n):ℚ) = _ at hs
  rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one] at hs
  nlinarith only [hs]

end Dary.Root.Triple
