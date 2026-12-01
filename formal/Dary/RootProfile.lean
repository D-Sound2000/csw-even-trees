import Dary.RootMarks
import Dary.ProfileEquations
import Dary.LeafSingle
import Dary.StarHost

/-! Identification of the arithmetic table with copies on actual leaf subsets. -/
namespace Dary.Root
noncomputable section
open Classical

/-- Zero is the vacant slot, while every positive width requests the corresponding even shape. -/
def evenSlot (d : Nat) (hd : 2 ≤ d) (k : Nat) : Option Shape :=
  if hk : 0 < k then some (shape (evenTree d k hd hk)) else none

@[simp] theorem evenSlot_zero (d) (hd : 2 ≤ d) : evenSlot d hd 0 = none := by simp [evenSlot]

theorem evenSlot_pos {d k : Nat} (hd : 2 ≤ d) (hk : 0 < k) :
    evenSlot d hd k = some (shape (evenTree d k hd hk)) := dif_pos hk

theorem evenSlot_injective (d : Nat) (hd : 2 ≤ d) : Function.Injective (evenSlot d hd) := by
  intro k l he
  cases k with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => simp [evenSlot, Nat.zero_lt_succ] at he
  | succ k =>
    cases l with
    | zero => simp [evenSlot, Nat.zero_lt_succ] at he
    | succ l =>
      rw [evenSlot_pos hd (Nat.zero_lt_succ _), evenSlot_pos hd (Nat.zero_lt_succ _)] at he
      simpa only [leaves_evenTree] using leaves_eq_of_sameShape (shape_eq_shape.mp (Option.some.inj he))

theorem adjacent_slots_ne (d : Nat) (hd : 2 ≤ d) (p : Nat) :
    evenSlot d hd p ≠ evenSlot d hd (p+1) :=
  fun he => Nat.ne_of_lt (Nat.lt_succ_self _) (evenSlot_injective d hd he)

/-- All positive widths have exactly the canonical balanced bag of d requested slots,
including the empty entries of targets below arity. -/
theorem even_arms {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    ∃ n : Nat, ∃ f : Fin n → Tree, 2 ≤ n ∧ n ≤ d ∧
      evenTree d k hd (by omega) = .node n f ∧
      List.replicate (d-n) none ++ List.ofFn (fun i => some (shape (f i))) =
        List.replicate (d-k%d) (evenSlot d hd (k/d)) ++
        List.replicate (k%d) (evenSlot d hd (k/d+1)) := by
  by_cases hkd : k < d
  · refine ⟨k, fun _ => .leaf, hk, hkd.le, evenTree_star hd hk hkd.le, ?_⟩
    simp [Nat.div_eq_of_lt hkd, Nat.mod_eq_of_lt hkd, ofFn_const, evenSlot]
  by_cases heq : k = d
  · subst k
    refine ⟨d, fun _ => .leaf, hd, le_rfl, evenTree_star hd hd le_rfl, ?_⟩
    have hp : 0 < d := by omega
    simp [Nat.div_self hp, ofFn_const, evenSlot]
  have hdk : d < k := by omega
  let f : Fin d → Tree := fun i => evenTree d (branchSize d k i) hd
    (branchSize_pos (by omega) (by omega) i)
  refine ⟨d, f, hd, le_rfl, evenTree_node hd hdk, ?_⟩
  have he : (fun i => some (shape (f i))) = fun i => evenSlot d hd (branchSize d k i) := by
    funext i
    exact (evenSlot_pos hd (branchSize_pos (by omega) (by omega) i)).symm
  rw [he, ← map_ofFn_eq (branchSize d k) (evenSlot d hd), ofFn_branchSize _ _ (by omega)]
  simp [Profile.capacities]

/-- Unrestricted host branches at a full root: the crossing contribution is exactly
the coefficient of the requested number of high target branches. -/
theorem copies_even_full_root {d k : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (ch : Fin d → Tree) :
    copies (evenTree d k hd (by omega)) (.node d ch) =
      (List.ofFn (fun i => copies (evenTree d k hd (by omega)) (ch i))).sum +
        Profile.marks (List.ofFn (fun i => (slotCount (evenSlot d hd (k/d)) (ch i),
          slotCount (evenSlot d hd (k/d+1)) (ch i)))) (k%d) := by
  classical
  obtain ⟨n, f, hn, _, he, hbag⟩ := even_arms hd hk
  have hkeys : crossKeys f d = markKeys (evenSlot d hd (k/d)) (evenSlot d hd (k/d+1)) d (k%d) := by
    ext a
    rw [cross_iff_padded hn, mem_markKeys_perm (adjacent_slots_ne _ _ _) (Nat.mod_lt _ (by omega)).le,
      hbag]
  rw [he, copies_node_split f hn, hkeys]
  exact congrArg (_ + ·) (mark_score (adjacent_slots_ne d hd (k/d)) d (k%d) (fun i q => slotCount q (ch i)))

/-- Extend actual copy counts with the usual zero conventions at a vacant host or target. -/
def sourceProfile (d : Nat) (hd : 2 ≤ d) (k n : Nat) : Nat :=
  if hn : 0 < n then slotCount (evenSlot d hd k) (evenTree d n hd hn)
  else if k = 0 then 1 else 0

@[simp] theorem sourceProfile_empty (d) (hd : 2 ≤ d) (n) : sourceProfile d hd 0 n = 1 := by
  by_cases hn : 0 < n <;> simp [sourceProfile, hn]

theorem sourceProfile_host {d n : Nat} (hd : 2 ≤ d) (k : Nat) (hn : 0 < n) :
    sourceProfile d hd k n = slotCount (evenSlot d hd k) (evenTree d n hd hn) :=
  dif_pos hn

theorem sourceProfile_eq_copies {d k n : Nat} (hd : 2 ≤ d) (hk : 0 < k) (hn : 0 < n) :
    sourceProfile d hd k n = copies (evenTree d k hd hk) (evenTree d n hd hn) := by
  rw [sourceProfile_host hd k hn, evenSlot_pos hd hk, slotCount_some]

@[simp] theorem sourceProfile_single (d) (hd : 2 ≤ d) (n) : sourceProfile d hd 1 n = n := by
  cases n with
  | zero => simp [sourceProfile]
  | succ n => rw [sourceProfile_eq_copies hd (by decide) (Nat.zero_lt_succ _), evenTree_one,
      copies_leaf, leaves_evenTree]

theorem sourceProfile_past {d k n : Nat} (hd : 2 ≤ d) (hnk : n < k) : sourceProfile d hd k n = 0 := by
  cases n with
  | zero => simp [sourceProfile, Nat.ne_of_gt hnk]
  | succ n =>
    rw [sourceProfile_eq_copies hd (by omega) (Nat.zero_lt_succ _)]
    exact copies_eq_zero_of_lt (by simpa only [leaves_evenTree] using hnk)

theorem sourceProfile_star {d k n : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ d) :
    sourceProfile d hd k n = n.choose k := by
  rw [sourceProfile_eq_copies hd (by omega) (by omega), evenTree_star hd hk (by omega),
    evenTree_star hd (by omega) hn, copies_star_star hk]

theorem ofFn_branch_apply {α : Type} {d n : Nat} (hd : 0 < d) (g : Nat → α) :
    List.ofFn (fun i => g (branchSize d n i)) =
      List.replicate (d-n%d) (g (n/d)) ++ List.replicate (n%d) (g (n/d+1)) := by
  rw [← map_ofFn_eq, ofFn_branchSize _ _ hd]
  simp [Profile.capacities]

theorem sourceProfile_branch {d k n : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (hn : d < n) :
    sourceProfile d hd k n = Profile.balancedStep d k n
      (fun j => sourceProfile d hd j (n/d)) (fun j => sourceProfile d hd j (n/d+1)) := by
  have hdp : 0 < d := by omega
  let ch : Fin d → Tree := fun i => evenTree d (branchSize d n i) hd
    (branchSize_pos hdp hn.le i)
  rw [sourceProfile_eq_copies hd (by omega) (by omega), evenTree_node hd hn]
  change copies (evenTree d k hd _) (.node d ch) = _
  rw [copies_even_full_root hd hk]
  have hwithin : (fun i => copies (evenTree d k hd (by omega)) (ch i)) =
      (fun i => sourceProfile d hd k (branchSize d n i)) := by
    funext i; exact (sourceProfile_eq_copies hd (by omega) (branchSize_pos hdp hn.le i)).symm
  have hmark : (fun i => (slotCount (evenSlot d hd (k/d)) (ch i),
          slotCount (evenSlot d hd (k/d+1)) (ch i))) =
      fun i => (sourceProfile d hd (k/d) (branchSize d n i),
        sourceProfile d hd (k/d+1) (branchSize d n i)) := by
    funext i
    simp only [sourceProfile_host _ _ (branchSize_pos hdp hn.le i), ch]
  rw [hwithin, hmark, ofFn_branch_apply hdp (sourceProfile d hd k),
    ofFn_branch_apply hdp (fun x => (sourceProfile d hd (k/d) x, sourceProfile d hd (k/d+1) x))]
  simp [Profile.balancedStep, natSum_append]

theorem sourceProfile_equations (d : Nat) (hd : 2 ≤ d) :
    Profile.ProfileEquations d (sourceProfile d hd) where
  emptyTarget := sourceProfile_empty d hd
  singleton := sourceProfile_single d hd
  unsupported := fun _ _ => sourceProfile_past hd
  star := fun _ _ => sourceProfile_star hd
  branch := fun _ _ hk _ => sourceProfile_branch hd hk

/-- The executable profile equals the number of actual, unordered induced copies. -/
theorem sourceProfile_eq_evenCount (d : Nat) (hd : 2 ≤ d) (k n : Nat) :
    sourceProfile d hd k n = Profile.evenCount d hd k n :=
  Profile.profile_unique d hd (sourceProfile_equations d hd) k n

theorem copies_even_eq_evenCount {d k n : Nat} (hd : 2 ≤ d) (hk : 0 < k) (hn : 0 < n) :
    copies (evenTree d k hd hk) (evenTree d n hd hn) = Profile.evenCount d hd k n :=
  (sourceProfile_eq_copies hd hk hn).symm.trans (sourceProfile_eq_evenCount d hd k n)

end
end Dary.Root
