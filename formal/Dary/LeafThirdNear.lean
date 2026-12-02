import Dary.LeafThirdCurvature

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

theorem states_pos {d : Nat} (hd : 2≤d) (xs : List Nat) :
    ∀ z∈xs.map (state d hd), PositiveRow z := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  change 0≤(evenCount d hd 2 x:ℚ) ∧ 0≤(evenCount d hd 3 x:ℚ)
  constructor <;> positivity

private theorem lower_row {d : Nat} (hd : 4≤d) {s a : Nat} (hs : 30≤s) (ha : s≤a)
    {H : ℚ} (hH : 0≤H) (hcap : H≤(3/5)*(s:ℚ)) :
    rowLE (stateMax (alpha d) H) (scaleRow (2/5) (state d (by omega) a)) := by
  let S : ℚ := s
  let A := alpha d
  have hA := (alpha_pos (by omega : 3≤d)).le
  have s30 : (30:ℚ)≤S := by dsimp only [S]; exact_mod_cast hs
  have s0 : 0≤S := by linarith
  have hsq := mul_le_mul hcap hcap hH (by positivity)
  have hcu := mul_le_mul hsq hcap hH (by positivity)
  have choose := cast_choose_pair s
  have lower := tripleB_lower (d:=d) (by omega) s
  have cs : (9/20)*S^2 ≤ (s.choose 2:ℚ) := by
    nlinarith only [choose,mul_nonneg (show 0≤S-10 by linarith) s0]
  have cub : 3/10*S^3 ≤ S*(S-1)*(S-2)/3 := by
    have sl := mul_nonneg s0 (show 0≤S*(S-30)+20 from
      add_nonneg (mul_nonneg s0 (by linarith)) (by norm_num))
    nlinarith only [sl]
  have hB : (3/10)*A*S^3 ≤ tripleB d (by omega) s := by
    nlinarith only [lower,mul_le_mul_of_nonneg_left cub hA]
  have cn := evenCount_mono (d:=d) (by omega) 2 ha
  have c3 := evenCount_mono (d:=d) (by omega) 3 ha
  rw [evenCount_pair,evenCount_pair] at cn
  have c2' : (s.choose 2:ℚ)≤a.choose 2 := by exact_mod_cast cn
  have c3' : tripleB d (by omega) s≤tripleB d (by omega) a := by unfold tripleB; exact_mod_cast c3
  constructor
  · change H^2/2 ≤ (2/5)*(evenCount d _ 2 a:ℚ)
    rw [evenCount_pair]
    dsimp only [S] at cs
    nlinarith only [hsq,cs,c2']
  · change A*H^3/3 ≤ (2/5)*tripleB d _ a
    dsimp only [S] at hB
    nlinarith only [mul_le_mul_of_nonneg_left hcu hA,hB,c3',
      mul_nonneg hA (show 0≤(s:ℚ)^3 by positivity)]

private theorem moving_floor (A H S : ℚ) (hA : 0≤A) (hH : 0≤H) (hS : 0≤S)
    (cap : H≤(3/5)*S) :
    let Q := quad (derivMax A H) (derivMax A H)
    let G := gainFloor A S
    (4/25)*Q.c≤G.c ∧ (4/25)*Q.m≤G.m ∧ (4/25)*Q.h≤G.h := by
  have hs := mul_le_mul cap cap hH (by positivity)
  have hc := mul_le_mul hs cap hH (by positivity)
  have hf := mul_le_mul hs hs (by positivity) (by positivity)
  dsimp [quad,derivMax,gainFloor]
  constructor
  · nlinarith only [hs,sq_nonneg S]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hc hA,mul_nonneg hA (pow_nonneg hS 3)]
  · nlinarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg A),mul_nonneg (sq_nonneg A) (pow_nonneg hS 4)]

private theorem replicate_le {V : RRow} {L : Nat→RRow} (tl : List Nat) (h : ∀ t∈tl, rowLE V (L t)) :
    List.Forall₂ rowLE (List.replicate tl.length V) (tl.map L) := by
  induction tl with
  | nil => exact .nil
  | cons t tl ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    exact .cons (h t (by simp)) (ih (fun t ht => h t (by simp [ht])))

private theorem pay_envelope {d s : Nat} (hd : 4≤d) (hs : 30≤s) (mid : List Nat)
    (hl : mid.length+2=d) (hm : ∀ t∈mid,s≤t) {H : ℚ} (hH : 0≤H) (cap : H≤(3/5)*(s:ℚ))
    (b : Nat) : envelope (alpha d) H (d-2) b ≤ applyQ (gainFloor (alpha d) s)
      (mid.map (state d (by omega))) b := by
  let A:=alpha d
  let U:=derivMax A H
  let V:=stateMax A H
  let L:=state d (show 2≤d by omega)
  have hA := (alpha_pos (show 3≤d by omega)).le
  cases mid with
  | nil => simp at hl; omega
  | cons a mid =>
    cases mid with
    | nil => simp at hl; omega
    | cons z tl =>
      have lena : d-2=tl.length+2 := by simp only [List.length_cons] at hl;omega
      have lo t (ht : t∈a::z::tl) : rowLE V (scaleRow (2/5) (L t)) :=
        lower_row hd hs (hm _ ht) hH cap
      have far (t : Nat) (ht : t∈tl) : rowLE V (L t) := by
        have p := states_pos (d:=d) (by omega) [t] (L t) (by simp [L])
        have h := lo t (by simp [ht])
        exact ⟨h.1.trans (by change (2/5)*(L t).1 ≤ _; linarith only [p.1]),
          h.2.trans (by change (2/5)*(L t).2 ≤ _; linarith only [p.2])⟩
      have hrows := replicate_le tl far
      let Z : List (ℚ×RRow) := [(1,U),(1,U),(2/5,L a),(2/5,L z)]
      have u : rowLE U (scaleRow 1 U) := by constructor <;> simp [scaleRow]
      have mono : envelope A H (d-2) b ≤ rationalMarks ((Z.map fun x => scaleRow x.1 x.2)++tl.map L) b := by
        rw [lena]
        apply mono_coeff (.cons u (.cons u (.cons (lo _ (by simp)) (.cons (lo _ (by simp)) hrows))))
        intro w hw
        change w ∈ U::U::List.replicate (tl.length+2) V at hw
        simp only [List.mem_cons,List.mem_replicate] at hw
        rcases hw with rfl | rfl | ⟨_,rfl⟩
        · exact deriv_pos A H hA hH
        · exact deriv_pos A H hA hH
        · exact value_pos A H hA hH
      rw [scaled_slots] at mono
      change _ ≤ (1*(1*((2/5)*((2/5)*1))))*rationalMarks (U::U::(a::z::tl).map L) b at mono
      norm_num only at mono
      apply mono.trans
      rw [expand_two,←apply_scale]
      have floors := moving_floor A H (s:ℚ) hA hH (by positivity) cap
      exact apply_le (states_pos _ _) floors.1 floors.2.1 floors.2.2 b

def pairDifference (L : Nat→RRow) (s t : Nat) (tail : List RRow) (b : Nat) : ℚ :=
  rationalMarks (L (s+1)::L t::tail) b-rationalMarks (L s::L (t+1)::tail) b

theorem pair_step {d : Nat} (hd : 2≤d) (s t : Nat) (tail : List RRow) (b : Nat) :
    let L := state d hd
    let D := deriv d hd
    let X := quad (D s) (D t)
    let Y := quad (L s) (accel d hd t)
    pairDifference L s (t+1) tail b - pairDifference L s t tail b =
      applyQ ⟨X.c-Y.c,X.m-Y.m,X.h-Y.h⟩ tail b := by
  dsimp only [pairDifference]
  rw [state_inc hd (t+1),state_inc hd t,state_inc hd s,deriv_inc hd t]
  rcases b with _ | (_ | b) <;> simp only [rationalMarks,applyQ,sumRow,quad] <;> ring1

/-- A pointwise bound on the within-branch curvature by the moving-pair
difference telescopes to the exact source-compatible natural-number gain. -/
theorem transfer_of_pointwise {d b s x : Nat} (hd : 2≤d) (gap : s+2≤x) (mid : List Nat)
    (one : ∀ t : Nat, s≤t → t<x-1 →
       targetU d hd b (t+1)-targetU d hd b t ≤
       pairDifference (state d hd) s (t+1) (mid.map (state d hd)) b -
       pairDifference (state d hd) s t (mid.map (state d hd)) b) :
    let C:=evenCount d hd
    let L:=natRow d hd
    let k:=2*d+b
    C k s+C k x+marks (L s::L x::mid.map L) b ≤
      C k (s+1)+C k (x-1)+marks (L (s+1)::L (x-1)::mid.map L) b := by
  let hd2 : 2≤d := by omega
  let C:=evenCount d hd2
  let L:=state d hd2
  let T:=mid.map L
  let U:=targetU d hd2 b
  let R:=fun t => pairDifference L s t T b
  have tel (v : Nat) (s_le : s≤v) (x_le : v≤x-1) : U v-U s ≤ R v-R s := by
    induction v,s_le using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h := one n hn (by omega)
      have he := ih (by omega)
      linarith
  have done := tel (x-1) (by omega) le_rfl
  have r0 : R s=0 := by
    unfold R pairDifference
    rw [perm_coeff (List.Perm.swap (L s) (L (s+1)) T)]
    simp
  rw [r0,sub_zero] at done
  have hs1 := telescoped_increment hd2 (2*d+b) s
  have hx1 := telescoped_increment hd2 (2*d+b) (x-1)
  rw [show x-1+1=x by omega] at hx1
  change _ ≤ R (x-1) at done
  dsimp only [R,pairDifference] at done
  rw [show x-1+1=x by omega] at done
  have coeff (u v : Nat) : rationalMarks (L u::L v::T) b =
      (marks (natRow d hd2 u::natRow d hd2 v::mid.map (natRow d hd2)) b :ℚ) := by
    simpa [L,T,state,castRow,List.map_map,Function.comp_def] using
      rationalMarks_nat (natRow d hd2 u::natRow d hd2 v::mid.map (natRow d hd2)) b
  rw [coeff,coeff] at done
  dsimp only [U,targetU] at done
  dsimp only
  zify
  have hs' := congrArg (fun z : Nat => (z:ℤ)) hs1
  have hx' := congrArg (fun z : Nat => (z:ℤ)) hx1
  push_cast at hs' hx'
  have hz : ((increment (evenCount d hd2) (2*d+b) (x-1):Nat):ℤ) -
      increment (evenCount d hd2) (2*d+b) s ≤
      (marks (natRow d hd2 (s+1)::natRow d hd2 (x-1)::mid.map (natRow d hd2)) b:ℤ) -
      marks (natRow d hd2 s::natRow d hd2 x::mid.map (natRow d hd2)) b := by exact_mod_cast done
  omega

theorem large_transfer {d b s x : Nat} (hd : 4≤d) (hb : 1≤b) (bd : b≤d)
    (hs : 30≤s) (gap : s+2≤x) (hx : x≤2*s+3) (mid : List Nat)
    (hl : mid.length+2=d) (hmin : ∀ t∈mid,s≤t) :
    let C:=evenCount d (show 2≤d by omega)
    let L:=natRow d (show 2≤d by omega)
    let k:=2*d+b
    C k s+C k x+marks (L s::L x::mid.map L) b ≤
      C k (s+1)+C k (x-1)+marks (L (s+1)::L (x-1)::mid.map L) b := by
  let hd2 : 2≤d := by omega
  let C:=evenCount d hd2
  let L:=state d hd2
  let T:=mid.map L
  let U:=targetU d hd2 b
  let R:=fun t => pairDifference L s t T b
  let a:=s/2+1
  let H:ℚ:=(a:ℚ)+1
  have hH : 0≤H := by dsimp [H]; positivity
  have hcap : H≤(3/5)*(s:ℚ) := by
    have hc : 5*(a+1)≤3*s := by dsimp [a];omega
    have hh : (5:ℚ)*((a:ℚ)+1)≤3*(s:ℚ) := by exact_mod_cast hc
    dsimp [H]; linarith
  have bound := pay_envelope hd hs mid hl hmin hH hcap b
  have one (t : Nat) (ht : s≤t) (tx : t<x-1) : U (t+1)-U t ≤ R (t+1)-R t := by
    have hmul := Nat.mul_le_mul_right a hd
    have hns : t≤d*a := by dsimp [a] at hmul ⊢;omega
    have env := target_curvature hd hb bd t a hns
    have loc := local_gain hd hs ht
    let DX := quad (deriv d hd2 s) (deriv d hd2 t)
    let MX := quad (state d hd2 s) (accel d hd2 t)
    have tp := apply_le (x:=gainFloor (alpha d) (s:ℚ)) (y:=⟨DX.c-MX.c, DX.m-MX.m,DX.h-MX.h⟩)
      (states_pos (d:=d) hd2 mid) loc.1 loc.2.1 loc.2.2 b
    rw [show R (t+1)-R t = _ from pair_step hd2 s t T b]
    exact env.trans (bound.trans tp)
  exact transfer_of_pointwise hd2 gap mid one

end Dary.Root.Triple
