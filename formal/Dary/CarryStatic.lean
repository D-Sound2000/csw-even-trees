import Dary.CarryData

namespace Dary.Carry
open Dary.Profile

theorem static_length {d : ℕ} (hd : 2≤d) (q : ℕ) : (staticCap d q).length=d-2 := by
  have hr := Nat.mod_lt q (by omega : 0<d)
  unfold staticCap
  split <;> simp <;> omega

theorem static_twice_le {d : ℕ} (hd : 2≤d) (n : ℕ) {x : ℕ} (hx : x∈staticCap d n) :
    2*x≤n := by
  have hr := Nat.mod_lt n (by omega : 0<d)
  have div := Nat.mod_add_div n d
  have mul := Nat.mul_le_mul_right (n/d) hd
  unfold staticCap at hx
  split at hx
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    omega
  · rcases List.mem_append.mp hx with lo|hi
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp lo
      omega
    · obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hi
      omega

theorem static_weight_room {d p q : ℕ} (hd : 2≤d) (hp : 0<p)
    (z : ℚ×ℚ) (hz : z∈(staticCap d q).map (rationalState (evenCount d hd) p)) :
    2*z.1≤(evenCount d hd p q : ℚ) ∧ 2*z.2≤(evenCount d hd (p+1) q : ℚ) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have bound := static_twice_le hd q hx
  have h (w : ℕ) (hw : 0<w) : 2*evenCount d hd w x≤evenCount d hd w q := by
    calc
      2*evenCount d hd w x = evenCount d hd w x + evenCount d hd w x := by omega
      _ ≤ evenCount d hd w (x+x) := evenCount_superadd hd hw x x
      _ ≤ evenCount d hd w q := evenCount_mono hd w (by omega)
  simp only [rationalState]
  exact ⟨by exact_mod_cast h p hp,by exact_mod_cast h (p+1) (by omega)⟩

theorem static_nonnegative {d p q : ℕ} (hd : 2≤d) (z : ℚ×ℚ)
    (hz : z∈(staticCap d q).map (rationalState (evenCount d hd) p)) :
    0≤z.1 ∧ 0≤z.2 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem static_dominated {d p q : ℕ} (hd : 2≤d) (hp : 0<p) (c : ℕ) :
    rationalMarks ((staticCap d q).map (rationalState (evenCount d hd) p)) c ≤
      crossing (d-2) c (evenCount d hd p q) (evenCount d hd (p+1) q) := by
  let xs := (staticCap d q).map (rationalState (evenCount d hd) p)
  have hx := static_nonnegative (d:=d) (p:=p) (q:=q) hd
  have h := amplify_marks xs (Nat.cast_nonneg (evenCount d hd p q))
    (Nat.cast_nonneg (evenCount d hd (p+1) q)) hx (static_weight_room hd hp) c
  have e : xs.length=d-2 := by simp [xs,static_length hd]
  rw [e] at h
  have pow : (1:ℚ)≤2^(d-2) := one_le_pow₀ (by norm_num)
  have w := mul_le_mul_of_nonneg_right pow (rationalMarks_nonneg xs hx c)
  simpa using le_trans w h

end Dary.Carry
