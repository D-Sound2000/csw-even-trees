import Dary.CarryStatic
import Dary.LeafIncrement

namespace Dary.Carry
open Dary.Profile

/-- Summing the increasing first differences gives the supporting line
at a smaller host size s. -/
theorem convex_tangent {d : ℕ} (hd : 2≤d) (i s h : ℕ) :
    evenCount d hd i s + h*increment (evenCount d hd) i s ≤ evenCount d hd i (s+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := telescoped_increment hd i (s+h)
    have mono := evenCount_increment_mono hd i (Nat.le_add_right s h)
    rw [Nat.succ_mul,←Nat.add_assoc s h 1]
    omega

/-- A single cloning bound and convexity already yield threefold room
whenever the source width is at least two and q≥2s. -/
theorem triple_room {d K i q s : ℕ} (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (hi : 2≤i) (hK : i<K) (hqs : 2*s≤q) :
    3*evenCount d hd i s ≤ evenCount d hd i q := by
  let F := evenCount d hd i
  have c := Root.FarRoot.clone_prior hd prior (show 0<i by omega) hK s
  have e := telescoped_increment hd i s
  have hh := convex_tangent hd i s s
  have ht := evenCount_mono hd i (show s+s≤q by omega)
  have H := Nat.mul_le_mul_right (F s) hi
  have add : (s+i)*F s = s*F s+i*F s := Nat.add_mul .. 
  change (s+i)*F s≤s*F (s+1) at c
  change F s + _ = F (s+1) at e
  rw [add,←e,Nat.mul_add] at c
  change F s + s*_ ≤ F (s+s) at hh
  change F (s+s) ≤ F q at ht
  change 3*F s≤F q
  omega

/-- The exceptional ternary size q=2 is the only q with a nonzero
static size s and q<5s/2. -/
theorem ternary_static_size (q : ℕ) {s : ℕ} (hs : s∈staticCap 3 q) (he : q≠2) :
    5*s≤2*q := by
  have h := Nat.mod_add_div q 3
  have r := Nat.mod_lt q (by decide : 0<3)
  unfold staticCap at hs
  split at hs
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
    omega
  · rcases List.mem_append.mp hs with lo|hi
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp lo
      omega
    · obtain ⟨pos,rfl⟩ := List.mem_replicate.mp hi
      omega

theorem ternary_factor {K i q s : ℕ} (prior : Root.EarlierColumns 3 (by decide) K)
    (hi : 0<i) (hK : i<K) (hs : s∈staticCap 3 q) (he : q≠2) :
    5*evenCount 3 (by decide) i s ≤ 2*evenCount 3 (by decide) i q := by
  by_cases h : i=1
  · subst i; simpa using ternary_static_size q hs he
  · have h₃ := triple_room (by decide : 2≤3) prior (by omega : 2≤i) hK
      (static_twice_le (by decide : 2≤3) q hs)
    omega

def ternaryGain (q : ℕ) : ℚ := if q=2 then 2 else 5/2

theorem ternary_room {K p q : ℕ} (prior : Root.EarlierColumns 3 (by decide) K)
    (hp : 0<p) (hK : p+1<K) (s : ℕ) (hs : s∈staticCap 3 q) (i : ℕ) (hi : i=p ∨ i=p+1) :
    ternaryGain q*(evenCount 3 (by decide) i s:ℚ) ≤ evenCount 3 (by decide) i q := by
  unfold ternaryGain
  split
  · have hw := static_weight_room (by decide : 2≤3) (p:=p) hp
      (rationalState (evenCount 3 (by decide)) p s) (List.mem_map_of_mem hs)
    rcases hi with rfl|rfl
    · exact hw.1
    · exact hw.2
  · rename_i h
    have hb : 0<i := by omega
    have hb' : i<K := by omega
    have H : (5:ℚ)*evenCount 3 (by decide) i s ≤ 2*evenCount 3 (by decide) i q := by
      exact_mod_cast ternary_factor prior hb hb' hs h
    linarith only [H]

end Dary.Carry
