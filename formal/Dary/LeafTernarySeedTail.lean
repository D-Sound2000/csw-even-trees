import Dary.LeafTernarySpread
import Dary.LeafTernaryEndpoint
import Dary.RootRelative

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.Carry.Tail Dary.Root.Scale

/-- For widths three and four, the usual static-slot estimate covers the
lower part of the comparable interval with the same rational constants. -/
theorem small_seed_near {k s x : Nat} (prior : EarlierColumns 3 (by decide) k)
    (p3 : 3≤k/3) (p4 : k/3≤4) (ss : 256≤s) (gap : s+2≤x) (near : 4*x≤5*s)
    (mid : List Nat) (len : mid.length+2=3) (range : ∀u∈mid,s≤u ∧ u≤x) :
    partitionScore 3 (by decide) k (s::x::mid) ≤
      partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  let p:=k/3
  have all := light_spread (k:=k) prior (by omega : 0<k/3) (by omega) p4 ss (by omega : s≤x) (by omega)
  have sp : 0<(s:ℚ) := by exact_mod_cast (by omega : 0<s)
  have rat : (x:ℚ)/s≤5/4 := by
    apply (div_le_iff₀ sp).2
    have hh : (4:ℚ)*x≤5*(s:ℚ) := by exact_mod_cast near
    linarith
  have spread : widthRatio (evenCount 3 (by decide)) p x ≤
      (21/16)*widthRatio (evenCount 3 (by decide)) p s := by
    apply all.trans
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith only [rat]
  have xx : x-1+1=x := by omega
  have step:=transfer_of_rates (d:=3) (k:=k) (s:=s) (y:=x-1) (by decide) prior mid len
    (by simpa only [xx] using range) (by omega) (by omega) (by omega) (by omega)
    (21/16) (23/10) (63/50) (by norm_num) (by norm_num) (by norm_num) (by rwa [xx])
  rw [xx] at step
  apply step
  · intro t st tx a ha
    have e := static_linear (d:=3) (h:=3) (by decide) (by decide) (show t+2≤x by omega) ha
    have h : 23*(a+k/3-1)≤10*s := by omega
    have h' : (23:ℚ)*((a:ℚ)+(k/3:Nat)-1)≤10*(s:ℚ) := by
      have co := congrArg (fun n : Nat => (n:ℚ)) (show a+k/3=(a+k/3-1)+1 by omega)
      push_cast at co
      have h0 : (23:ℚ)*(a+k/3-1:Nat)≤10*(s:ℚ) := by exact_mod_cast h
      linarith only [co,h0]
    exact ⟨by omega,by linarith only [h']⟩
  · intro t st tx
    have h : 50*(t+1-k/3)≤63*(s+1-k/3) := by omega
    have hh : (50:ℚ)*((t:ℚ)+1-(k/3:Nat))≤63*((s:ℚ)+1-(k/3:Nat)) := by
      rw [←Nat.cast_succ,←Nat.cast_succ,←Nat.cast_sub (by omega : k/3≤t+1),←Nat.cast_sub (by omega : k/3≤s+1)]
      exact_mod_cast h
    linarith only [hh]
  · rcases (show k/3=3 ∨ k/3=4 by omega) with h|h <;> rw [h] <;> norm_num

/-- A relative gain for the summed mixed assignments suffices. The two
asymmetric mixed products individually need not pay the within-branch cost. -/
theorem grouped_step {k s x : Nat} (hk : 2≤k) (gap : s+2≤x) (mid : List Nat)
    (len : mid.length+2=3) (lo : ∀u∈mid,s≤u)
    (sign : let C:=evenCount 3 (by decide); let p:=k/3
      let f:=C p; let g:=C (p+1)
      (2*s+1)*(f s*f x)≤2*s*(f (s+1)*f (x-1)) ∧
      (2*s+1)*(f s*g x+g s*f x)≤2*s*(f (s+1)*g (x-1)+g (s+1)*f (x-1)) ∧
      (2*s+1)*(g s*g x)≤2*s*(g (s+1)*g (x-1))) :
    partitionScore 3 (by decide) k (s::x::mid) ≤ evenCount 3 (by decide) k (s::x::mid).sum ∨
    partitionScore 3 (by decide) k (s::x::mid) ≤ partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  let C:=evenCount 3 (by decide)
  let p:=k/3
  let row:=columnState C p
  apply FarRoot.relative_crossing_step (by decide) hk mid (outer_mass mid lo len) gap _ (evenCount_payment (by decide) hk)
  have pair (i : Nat) : (2*s+1)*marks [row s,row x] i≤2*s*marks [row (s+1),row (x-1)] i := by
    rcases i with _|(_|(_|i))
    · simpa [row,columnState,C,p] using sign.1
    · simpa [row,columnState,C,p] using sign.2.1
    · simpa [row,columnState,C,p] using sign.2.2
    · simp [marks_past]
  have out:=Dary.Far.marks_extend (2*s+1) (2*s) pair (mid.map row) (k%3)
  have swap (u v : Nat) : marks (mid.map row++[row u,row v]) (k%3)=marks ((u::v::mid).map row) (k%3) :=
    marks_perm (List.perm_append_comm (l₁:=mid.map row) (l₂:=[row u,row v])) _
  rw [swap,swap] at out
  exact out

end Dary.Root.TernaryEndpoint
