import Dary.CertOuterGeometry
import Dary.CertBounds

namespace Dary.CertFiniteOrder
open Root.Scale

/-- A root below the far threshold belongs to the unscaled certificate.
The strict inequality accounts for the minus one in the archived cutoff. -/
theorem low_top {d p s x : Nat} (hd : 3≤d) (hp : 1≤p)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) : x≤CertLow.top d p s := by
  let A:=d-1
  have ap : 2≤A*p := by
    have h:=Nat.mul_le_mul (show 2≤A by dsimp [A]; omega) hp; omega
  have eq : A*p-1+1=A*p := by omega
  change A*p*x<A*(p+1)*(s+p)+x at near
  rw [←eq,Nat.add_mul,Nat.one_mul] at near
  apply (Nat.le_div_iff_mul_le (by omega : 0<A*p-1)).mpr
  change x*(A*p-1)≤A*(p+1)*(s+p)-1
  rw [Nat.mul_comm]; omega

/-- Nonfar roots remain in the normalized terminal band even when p, s and
x have different residues at P. The integer endpoint is floor((x-1)/P). -/
theorem compact_top {d P p s x : Nat} (hd : 3≤d) (big : d≤P) (jl : 1≤p/P)
    (xp : 0<x) (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) :
    (x-1)/P≤Terminal.top d (p/P) (s/P) := by
  let A:=d-1
  let j:=p/P
  let S:=s/P
  let Z:=(x-1)/P
  let t:=d*j
  have A2 : 2≤A := by dsimp [A]; omega
  have P0 : 0<P := by omega
  have t0 : 1≤t := Nat.mul_pos (by omega) jl
  have tp : t≤p := (Nat.mul_le_mul_right j big).trans (by
    dsimp only [j]; simpa only [Nat.mul_comm] using Nat.div_mul_le_self p P)
  have at2 : 2≤A*t := by have h:=Nat.mul_le_mul A2 t0; omega
  have ap2 : 2≤A*p := at2.trans (Nat.mul_le_mul_left A tp)
  have rr : (A*t-1)*(A*(p+1))≤(A*(t+1))*(A*p-1) := by
    have e : A*t-1+1=A*t := by omega
    have f : A*p-1+1=A*p := by omega
    have e' := congrArg (fun v : Nat=>v*(A*(p+1))) e
    have f' := congrArg (fun v : Nat=>v*(A*(t+1))) f
    have b := Nat.mul_le_mul_left (A*A+A) tp
    nlinarith only [e',f',b]
  have raw:=CertStarTilt.far_ratio (by omega : 0<A*t-1) (by omega : 0<A*p) near rr
  have floorX : P*Z<x := by
    have zz:=Nat.div_mul_le_self (x-1) P
    rw [Nat.mul_comm] at zz; dsimp only [Z]; omega
  have bump (n : Nat) : n+1≤P*(n/P+1) := by
    have h:=Nat.mod_add_div n P; have l:=Nat.mod_lt n P0
    rw [Nat.mul_add,Nat.mul_one]; omega
  have sn:=bump s; have pn:=bump p
  change s+1≤P*(S+1) at sn
  change p+1≤P*(j+1) at pn
  have l:=Nat.mul_lt_mul_of_pos_left floorX (by omega : 0<A*t-1)
  have r:=Nat.mul_le_mul_left (A*(t+1)) (show s+p≤P*(S+j+2) by nlinarith only [sn,pn])
  have clear : P*((A*t-1)*Z)<P*(A*(t+1)*(S+j+2)) := by nlinarith only [l,raw,r]
  have last:=Nat.lt_of_mul_lt_mul_left clear
  apply (Nat.le_div_iff_mul_le (by omega : 0<A*t-1)).mpr
  change Z*(A*t-1)≤A*(t+1)*(S+j+2)-1
  rw [Nat.mul_comm]; omega

/-- Active minimum ranges in the compact proof fit the finite rows at
every normalized scale. The ternary certificate even permits s=13p. -/
theorem compact_rows {d P p s : Nat} (pd : 0<P)
    (ter : d=3 → s≤13*p) (other : d≠3 → s<24*p) :
    s/P < CertNormalized.rowStop d (p/P) := by
  have zz:=Nat.div_mul_le_self s P
  have r:=Nat.mod_add_div p P; have rem:=Nat.mod_lt p pd
  have pn : p<P*(p/P+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  by_cases eq : d=3
  · have fs:=ter eq
    have pm:=Nat.mul_lt_mul_of_pos_left pn (by decide : 0<13)
    have l : (s/P)*P < (13*(p/P+1))*P := by nlinarith only [zz,fs,pm]
    have ll:=Nat.lt_of_mul_lt_mul_right l
    simp only [CertNormalized.rowStop,eq,if_true]; omega
  · have fs:=other eq
    have pm:=Nat.mul_lt_mul_of_pos_left pn (by decide : 0<24)
    have l : (s/P)*P < (24*(p/P+1))*P := by nlinarith only [zz,fs,pm]
    simpa only [CertNormalized.rowStop,if_neg eq] using Nat.lt_of_mul_lt_mul_right l

/-- Convert the terminal ceil coordinate to the exact successor used by the
archived tests. Positivity is needed precisely at x=0. -/
theorem ceil_eq_previous {P x : Nat} (PP : 0<P) (xp : 0<x) :
    ceilQ P x=(x-1)/P+1 := by
  let q:=(x-1)/P
  have eq:=Nat.mod_add_div (x-1) P
  have rem:=Nat.mod_lt (x-1) PP
  have lo : P*q<x := by dsimp [q]; omega
  have hi : x≤P*(q+1) := by rw [Nat.mul_add,Nat.mul_one]; dsimp [q]; omega
  have right := (ceilQ_le_iff PP).mpr hi
  by_contra! no
  have upper : ceilQ P x≤q := by omega
  have imp := (ceilQ_le_iff PP).mp upper
  omega

end Dary.CertFiniteOrder
