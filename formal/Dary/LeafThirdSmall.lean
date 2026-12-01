import Dary.LeafThirdPay

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

/-- Numeric payment at fixed moving capacities, with all repeated target slots
handled by the same coefficient. -/
def RootGain (d : Nat) (hd : 2≤d) (b s x : Nat) (mid : List Nat) : Prop :=
  let C := evenCount d hd
  let R := natRow d hd
  let k := 2*d+b
  C k s+C k x+marks (R s::R x::mid.map R) b ≤
    C k (s+1)+C k (x-1)+marks (R (s+1)::R (x-1)::mid.map R) b

theorem source_transfer_of_gain {d b s x : Nat} (hd : 2≤d) (bd : b≤d) (mid : List Nat)
    (len : mid.length+2=d) (gain : RootGain d hd b s x mid) :
    partitionScore d hd (2*d+b) (s::x::mid) ≤
    partitionScore d hd (2*d+b) ((s+1)::(x-1)::mid) := by
  rw [score_closed hd bd (by simpa using len),score_closed hd bd (by simpa using len)]
  dsimp only [RootGain] at gain
  simp only [List.map_cons,List.sum_cons]
  omega

private def cubicRow (v : ℚ) : RRow := (v*(v-1)/2, v*(v-1)*(v-2)/6)

theorem star_row {d n : Nat} (hd : 3≤d) (hn : 2≤n) (hnd : n≤d) :
    state d (by omega) n = cubicRow n := by
  have h3 : evenCount d (by omega) 3 n = n.choose 3 := by
    by_cases h : n<3
    · rw [evenCount_past d (by omega) h,Nat.choose_eq_zero_of_lt h]
    · exact evenCount_star (by omega) (by decide) (by omega) hnd
  have two := cast_choose_pair n
  have e := congrArg (fun k : Nat => (k:ℚ)) (Nat.choose_succ_right_eq n 2)
  simp only [Nat.cast_mul,Nat.cast_sub hn] at e
  change (n.choose 3:ℚ)*3=(n.choose 2:ℚ)*((n:ℚ)-2) at e
  have comb := congrArg (fun x : ℚ => x*((n:ℚ)-2)) two
  dsimp [state,castRow,natRow,cubicRow]
  rw [evenCount_pair,h3]
  apply Prod.ext
  · dsimp only;linarith only [two]
  · dsimp only at comb ⊢; nlinarith only [e,comb]

private theorem multinomial_transfer (s v : ℚ) (hs : 2≤s) (hv : s≤v) :
    let o:=quad (cubicRow s) (cubicRow (v+1))
    let n:=quad (cubicRow (s+1)) (cubicRow v)
    o.c≤n.c ∧ o.m≤n.m ∧ o.h≤n.h := by
  have e0 : (quad (cubicRow (s+1)) (cubicRow v)).c-(quad (cubicRow s) (cubicRow (v+1))).c =
      (v-s)*s*v/2 := by dsimp [quad,cubicRow];ring1
  have e1 : (quad (cubicRow (s+1)) (cubicRow v)).m-(quad (cubicRow s) (cubicRow (v+1))).m =
      (v-s)*s*v*(v+s-3)/6 := by dsimp [quad,cubicRow];ring1
  have e2 : (quad (cubicRow (s+1)) (cubicRow v)).h-(quad (cubicRow s) (cubicRow (v+1))).h =
      (v-s)*s*(s-1)*v*(v-1)/12 := by dsimp [quad,cubicRow];ring1
  have e : 0≤v-s := sub_nonneg.mpr hv
  have h0 : 0≤s := by linarith
  have h1 : 0≤v := by linarith
  have h2 : 0≤v+s-3 := by linarith
  have h3 : 0≤s-1 := by linarith
  have h4 : 0≤v-1 := by linarith
  dsimp only
  constructor
  · apply sub_nonneg.mp; rw [e0];exact div_nonneg (mul_nonneg (mul_nonneg e h0) h1) (by norm_num)
  constructor
  · apply sub_nonneg.mp; rw [e1];exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg e h0) h1) h2) (by norm_num)
  · apply sub_nonneg.mp; rw [e2];exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg e h0) h3) h1) h4) (by norm_num)

theorem small_star_gain {d b s x : Nat} (hd : 4≤d) (hb : 1≤b) (hs : 2≤s)
    (gap : s+2≤x) (hx : x≤d) (mid : List Nat) : RootGain d (by omega) b s x mid := by
  let hd2 : 2≤d := by omega
  let T := mid.map (state d hd2)
  let R:=natRow d hd2
  let L:=state d hd2
  let v:=x-1
  have hvs : s≤v := by dsimp [v];omega
  have hv : v+1=x := by dsimp [v];omega
  have hp : ∀ z∈T,PositiveRow z := by
    intro z hz
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hz
    change 0≤(evenCount d hd2 2 n:ℚ) ∧ 0≤(evenCount d hd2 3 n:ℚ)
    constructor <;> positivity
  have cmp : rationalMarks (L s::L x::T) b ≤ rationalMarks (L (s+1)::L v::T) b := by
    dsimp only [L]
    rw [expand_two,expand_two,star_row (by omega) hs (by omega),
      star_row (by omega) (n:=x) (by omega) hx,
      star_row (by omega) (n:=s+1) (by omega) (by omega),
      star_row (by omega) (n:=v) (by omega) (by omega)]
    have ranks := multinomial_transfer (s:ℚ) (v:ℚ) (by exact_mod_cast hs) (by exact_mod_cast hvs)
    rw [←hv,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    exact apply_le hp ranks.1 ranks.2.1 ranks.2.2 b
  have bridge (u w : Nat) : rationalMarks (L u::L w::T) b=(marks (R u::R w::mid.map R) b : ℚ) := by
    simpa [L,T,R,state,castRow,List.map_map,Function.comp_def] using
      rationalMarks_nat (R u::R w::mid.map R) b
  rw [bridge,bridge] at cmp
  have cmp' : marks (R s::R x::mid.map R) b ≤ marks (R (s+1)::R v::mid.map R) b := by
    exact_mod_cast cmp
  have cz n (h : n≤d) : evenCount d hd2 (2*d+b) n=0 := evenCount_past d hd2 (by omega)
  dsimp only [RootGain]
  rw [cz _ (by omega),cz _ hx,cz _ (by omega),cz _ (by omega)]
  simpa only [Nat.zero_add] using cmp'

end Dary.Root.Triple
