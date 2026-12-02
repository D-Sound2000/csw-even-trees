import Dary.CarryDifferences
import Dary.RootFar

namespace Dary.Carry
open Dary.Profile

/-- Width-specific source extremality supplies the rational clone and deletion
premises, including silent columns beyond the current host. -/
theorem source_growth {d K : ℕ} (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    {u : ℕ} (hu : 0<u) (hk : u<K) (q : ℕ) :
    Growth u q (countWindow d hd u q) := by
  let C := evenCount d hd u
  have cl (n : ℕ) : ((n:ℚ)+u)*C n ≤ (n:ℚ)*C (n+1) := by
    exact_mod_cast Root.FarRoot.clone_prior hd prior hu hk n
  have de : (((q:ℚ)+1)-u)*C (q+1) ≤ ((q:ℚ)+1)*C q := by
    by_cases h : u≤q+1
    · have h₀ := Root.FarRoot.delete_prior hd prior hu hk (Nat.zero_lt_succ q)
      simp only [Nat.add_one_sub_one] at h₀
      have e : ((q+1-u:ℕ):ℚ) = (q:ℚ)+1-u := by rw [Nat.cast_sub h,Nat.cast_add_one]
      rw [←e]
      exact_mod_cast h₀
    · have z : C (q+1)=0 := evenCount_past _ _ (by omega)
      rw [z,Nat.cast_zero,mul_zero]
      positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change 0≤(C (q-1):ℚ); positivity
  · change (C (q-1):ℚ) ≤ C q
    exact_mod_cast evenCount_mono hd u (Nat.sub_le q 1)
  · change (C q:ℚ) ≤ C (q+1)
    exact_mod_cast evenCount_mono_step hd q u
  · cases q with
    | zero =>
      have z : C 0=0 := evenCount_past _ _ hu
      change (u:ℚ)*C 0 ≤ (0-1)*((C 0:ℚ)-C 0)
      rw [z,Nat.cast_zero]
      norm_num
    | succ n =>
      change (u:ℚ)*C (n+1-1) ≤ ((n+1:ℕ)-1:ℚ)*((C (n+1):ℚ)-C (n+1-1))
      simp only [Nat.add_one_sub_one,Nat.cast_succ,add_sub_cancel_right]
      linarith only [cl n]
  · change (u:ℚ)*C q ≤ (q:ℚ)*((C (q+1):ℚ)-C q)
    linarith only [cl q]
  · change ((q:ℚ)+1)*((C (q+1):ℚ)-C q) ≤ (u:ℚ)*C (q+1)
    linarith only [de]

def staticCap (d n : ℕ) : List ℕ :=
  if n%d=0 then List.replicate (d-2) (n/d)
  else List.replicate (d-1-n%d) (n/d) ++ List.replicate (n%d-1) (n/d+1)

def rowWindow (d : ℕ) (hd : 2≤d) (j n : ℕ) (i : Bool) :=
  countWindow d hd (if i then j+1 else j) n

/-- Both coefficientwise local conclusions at a single width and host.
The coefficient d records the all-large parent. -/
def LocalRegular (d : ℕ) (hd : 2≤d) (j n : ℕ) : Prop :=
  let F := evenCount d hd
  let w := rowWindow d hd j n
  let xs := (staticCap d n).map (rationalState F j)
  (∀ k, 0 ≤ detCoeff k w) ∧
  ∀ c, c≤d → (countWindow d hd (d*j+c) n).second ≤
    weightedQuad (rationalMarks xs) c (fun k => detCoeff k w)

theorem staticCap_digits {d : ℕ} (hd : 0<d) (q : ℕ) :
    staticCap d (d*q)=List.replicate (d-2) q := by
  obtain ⟨hq,hm⟩ := quotient_remainder d q 0 hd hd
  simp only [Nat.add_zero] at hq hm
  simp [staticCap,hq,hm]

theorem staticCap_residue (a b q : ℕ) :
    staticCap (a+b+2) ((a+b+2)*q+(b+1)) =
      List.replicate a q ++ List.replicate b (q+1) := by
  obtain ⟨hq,hm⟩ := quotient_remainder (a+b+2) q (b+1) (by omega) (by omega)
  simp [staticCap,hq,hm,show a+b+2-1-(b+1)=a by omega]

end Dary.Carry
