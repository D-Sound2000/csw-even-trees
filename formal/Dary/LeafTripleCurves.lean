import Dary.LeafTripleBounds
import Dary.CarryBase

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def tripleW (d : Nat) (hd : 2≤d) (n : Nat) : ℚ :=
  tripleU d hd (n+1) - tripleU d hd n

theorem tripleW_nonnegative {d : Nat} (hd : 2≤d) (n : Nat) : 0≤tripleW d hd n := by
  apply sub_nonneg.mpr
  unfold tripleU
  exact_mod_cast evenCount_increment_mono_step hd n 3

theorem tripleW_upper {d : Nat} (hd : 3≤d) (n : Nat) :
    tripleW d (by omega) n ≤ beta d*((n:ℚ)+2) := by
  let hd2 : 2≤d := by omega
  let q := n/d
  let r := n%d
  let D : ℚ := d
  let R : ℚ := r
  let Q : ℚ := q
  let U := tripleU d hd2
  have hD : (3:ℚ)≤D := by dsimp only [D]; exact_mod_cast hd
  have beta0 : 0≤beta d := div_nonneg (by linarith only [hD] : 0≤D-2) (by linarith only [hD] : 0≤D)
  have he := triple_increment hd n
  change 2*U n=2*U q+(D-1)*(D-2)*Q^2+2*(D-2)*R*Q+R*(R-1) at he
  have hn' : (n:ℚ)=D*Q+R := by
    have hh : n=d*q+r := by rw [Nat.add_comm]; exact (Nat.mod_add_div n d).symm
    dsimp only [D,Q,R]; exact_mod_cast hh
  rcases step_residue d n (by omega) with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · have he' := triple_increment hd (n+1)
    dsimp only at he'
    rw [hq,hr] at he'
    push_cast at he'
    change 2*U (n+1)=2*U q+(D-1)*(D-2)*Q^2+2*(D-2)*(R+1)*Q+(R+1)*(R+1-1) at he'
    have w : tripleW d hd2 n=(D-2)*Q+R := by change U (n+1)-U n=_; nlinarith only [he,he']
    have hr' : R+2≤D := by dsimp only [R,D]; exact_mod_cast (show r+2≤d from h)
    have hbeta := beta_den hd
    change beta d * D = D-2 at hbeta
    rw [w,hn']
    change (D-2)*Q+R ≤ beta d*(D*Q+R+2)
    rw [show beta d*(D*Q+R+2) = (D-2)*Q+beta d*(R+2) by rw [← hbeta]; ring1]
    apply add_le_add_left
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_right hbad (show 0<D by linarith)
    have e : beta d*(R+2)*D=(D-2)*(R+2) := by rw [← hbeta]; ring1
    rw [e] at hh
    nlinarith only [hh,hr']
  · have hsib : siblings d n = siblings d (n+1) := by
      simp [siblings,hq,hr,show n%d=d-1 by omega]
    have h1 := Star.star_increment hd2 (show 2≤3 by decide) hd n
    have h2 := Star.star_increment hd2 (show 2≤3 by decide) hd (n+1)
    dsimp only at h1 h2
    rw [hq,←hsib] at h2
    have hw : tripleW d hd2 n = tripleW d hd2 q := by
      unfold tripleW tripleU
      rw [h1,h2]; push_cast; ring1
    rw [hw]
    have small := tripleW_upper hd q
    apply small.trans
    exact mul_le_mul_of_nonneg_left (add_le_add_right (by exact_mod_cast Nat.div_le_self n d) _) beta0
termination_by n
decreasing_by
  apply Nat.div_lt_self _ (by omega)
  by_contra hneg
  have hn : n=0 := by omega
  simp [hn] at h
  omega

end Dary.Root.Triple
