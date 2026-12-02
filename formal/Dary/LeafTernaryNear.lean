import Dary.LeafTernaryPay
import Dary.LeafThirdNear

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

/-- A single static ternary branch pays at most 23/50 of its actual profile. -/
private theorem static_floor {s z : Nat} (hs : 256≤s) (hz : s≤z) {H : ℚ} (hH : 0≤H)
    (cap : H≤(27/40)*(s:ℚ)) :
    rowLE (stateMax (alpha 3) H) (scaleRow (23/50) (state 3 (by decide) z)) := by
  let S:ℚ:=s
  let A:=alpha 3
  have ha : 0≤A := (alpha_pos (d:=3) (by decide)).le
  have sp : 256≤S := by dsimp [S];exact_mod_cast hs
  have s0 : 0≤S := by linarith
  have sq := mul_le_mul cap cap hH (by positivity)
  have cu := mul_le_mul sq cap hH (by positivity)
  have pair := cast_choose_pair s
  have lower := tripleB_lower (d:=3) (by decide) s
  have s2 := evenCount_mono (d:=3) (by decide) 2 hz
  rw [evenCount_pair,evenCount_pair] at s2
  have s2' : (s.choose 2:ℚ)≤z.choose 2 := by exact_mod_cast s2
  have s3 := evenCount_mono (d:=3) (by decide) 3 hz
  have s3' : tripleB 3 (by decide) s≤tripleB 3 (by decide) z := by unfold tripleB;exact_mod_cast s3
  have p := mul_nonneg s0 (show 0≤S-256 by linarith)
  have pp := mul_nonneg (sq_nonneg S) (show 0≤S-256 by linarith)
  have v : ((27/40)*S)^3/3 ≤ (23/50)*(S*(S-1)*(S-2)/3) := by
    nlinarith only [pp,sq_nonneg S,s0]
  constructor
  · change H^2/2≤(23/50)*(evenCount 3 _ 2 z:ℚ)
    rw [evenCount_pair]
    change 2*(s.choose 2:ℚ)=S*(S-1) at pair
    nlinarith only [sq,pair,s2',p,s0]
  · change A*H^3/3≤(23/50)*tripleB 3 _ z
    nlinarith only [mul_le_mul_of_nonneg_left cu ha,mul_le_mul_of_nonneg_left v ha,lower,s3']

private theorem ternary_payment {s z : Nat} (hs : 256≤s) (hz : s≤z) {H : ℚ} (hH : 0≤H)
    (cap : H≤(27/40)*(s:ℚ)) (b : Nat) :
    envelope (alpha 3) H 1 b ≤ applyQ (ternaryFloor (alpha 3) s) [state 3 (by decide) z] b := by
  let S:ℚ:=s
  let A:=alpha 3
  let U:=derivMax A H
  let V:=stateMax A H
  let Z:=state 3 (by decide) z
  have ha := (alpha_pos (d:=3) (by decide)).le
  have L := static_floor hs hz hH cap
  have ru : rowLE U (scaleRow 1 U) := by constructor <;> simp [scaleRow]
  let rows : List (ℚ×RRow) := [(1,U),(1,U),(23/50,Z)]
  have paid : envelope A H 1 b ≤ rationalMarks ((rows.map fun x => scaleRow x.1 x.2)++[]) b := by
    apply mono_coeff (.cons ru (.cons ru (.cons L .nil)))
    intro w hw
    change w∈[U,U,V] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact deriv_pos _ _ ha hH
    · exact deriv_pos _ _ ha hH
    · exact value_pos _ _ ha hH
  rw [scaled_slots] at paid
  change _ ≤ (1*(1*((23/50)*1)))*rationalMarks [U,U,Z] b at paid
  norm_num only at paid
  apply paid.trans
  rw [expand_two,←apply_scale]
  have sq := mul_le_mul cap cap hH (by positivity)
  have cu := mul_le_mul sq cap hH (by positivity)
  have qu := mul_le_mul sq sq (by positivity) (by positivity)
  apply apply_le (states_pos (d:=3) (by decide) [z])
  · dsimp [quad,U,derivMax,ternaryFloor]
    nlinarith only [sq,sq_nonneg (s:ℚ)]
  · dsimp [quad,U,derivMax,ternaryFloor]
    nlinarith only [mul_le_mul_of_nonneg_left cu ha,mul_nonneg ha (show 0≤(s:ℚ)^3 by positivity)]
  · dsimp [quad,U,derivMax,ternaryFloor]
    nlinarith only [mul_le_mul_of_nonneg_left qu (sq_nonneg A),mul_nonneg (sq_nonneg A) (show 0≤(s:ℚ)^4 by positivity)]

theorem large_ternary {b s x : Nat} (hb : 1≤b) (bd : b≤3) (hs : 256≤s) (gap : s+2≤x)
    (hx : x≤2*s+3) (mid : List Nat) (hl : mid.length+2=3) (lower : ∀ z∈mid,s≤z) :
    let C:=evenCount 3 (by decide)
    let R:=natRow 3 (by decide)
    let k:=6+b
    C k s+C k x+marks (R s::R x::mid.map R) b ≤
       C k (s+1)+C k (x-1)+marks (R (s+1)::R (x-1)::mid.map R) b := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (by omega : mid.length=1)
  have hz := lower z (by simp)
  let a:=(2*s+3)/3
  let H:ℚ:=(a:ℚ)+1
  have cap : H≤(27/40)*(s:ℚ) := by
    have h : 40*(a+1)≤27*s := by dsimp [a];omega
    have h' : (40:ℚ)*((a:ℚ)+1)≤27*(s:ℚ) := by exact_mod_cast h
    dsimp only [H];linarith only [h']
  have pay := ternary_payment hs hz (H:=H) (by dsimp [H];positivity) cap b
  apply transfer_of_pointwise (d:=3) (by decide) gap [z]
  intro t ht tx
  have natcut : t≤3*a := by dsimp [a];omega
  have curv := target_curvature_general (d:=3) (by decide) hb bd t a natcut
  have loc := local_gain_ternary hs ht
  let D:=quad (deriv 3 (by decide) s) (deriv 3 (by decide) t)
  let M:=quad (state 3 (by decide) s) (accel 3 (by decide) t)
  have cmp := apply_le (x:=ternaryFloor (alpha 3) s) (y:=⟨D.c-M.c,D.m-M.m,D.h-M.h⟩)
    (states_pos (d:=3) (by decide) [z]) loc.1 loc.2.1 loc.2.2 b
  rw [pair_step]
  exact curv.trans (pay.trans cmp)

end Dary.Root.Triple
