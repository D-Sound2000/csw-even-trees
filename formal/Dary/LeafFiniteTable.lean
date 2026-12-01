import Dary.CertThird
import Dary.LeafThirdSmall

namespace Dary.Root.Triple
open Dary.Profile Dary.CertNormalized Dary.Carry

/-- A balanced lookup tree keeps the kernel cost logarithmic in the size of
a witness table. Split keys are checked indirectly by the recurrence. -/
inductive NatTable where
  | value (v : Nat)
  | branch (split : Nat) (small large : NatTable)

def NatTable.lookup : NatTable → Nat → Nat
  | .value v,_ => v
  | .branch cut l r,n => if n<cut then l.lookup n else r.lookup n

/-- Short intervals are checked directly by kernel reduction. -/
def intervalTest (f : Nat→Bool) (s : Nat) : Nat→Bool
  | 0 => true
  | n+1 => f (s+n) && intervalTest f s n

theorem interval_sound {f : Nat→Bool} {s len k : Nat} (h : intervalTest f s len=true)
    (a : s≤k) (b : k<s+len) : f k=true := by
  induction len with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,prev⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : k=s+n
    · exact he ▸ last
    · exact ih prev (by omega)

def tableRec (T : Nat→Nat→Nat) (k n : Nat) : Nat :=
  if k=0 then 1 else if k=1 then n else if n<k then 0 else if n≤3 then n.choose k else
    balancedStep 3 k n (fun j => T j (n/3)) (fun j => T j (n/3+1))

theorem table_sound (T : Nat→Nat→Nat) {K N : Nat}
    (table : ∀ n, n≤N → ∀ k, k≤K → T k n=tableRec T k n) :
    ∀ n, n≤N → ∀ k, k≤K → T k n=evenCount 3 (by decide) k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro nN k kK
    rw [table n nN k kK,tableRec,evenCount]
    split <;> rename_i hzero
    · simp [hzero]
    split <;> rename_i hone
    · simp [hzero,hone]
    split <;> rename_i past
    · simp [hzero,hone,past]
    split <;> rename_i small
    · simp [hzero,hone,past,small]
    have lo : n/3<n := by omega
    have hi : n/3+1<n := by omega
    have pK : k/3≤K := by omega
    have ppK : k/3+1≤K := by omega
    simp only [balancedStep,ih _ lo (by omega) _ kK,ih _ hi (by omega) _ kK,
      ih _ lo (by omega) _ pK,ih _ hi (by omega) _ pK,
      ih _ lo (by omega) _ ppK,ih _ hi (by omega) _ ppK]

def tablePatch (T : Nat→Nat→Nat) (p s x b : Nat) : Bool :=
  @decide (Dary.CertLow.patch T 3 p s x b) (by unfold Dary.CertLow.patch;infer_instance)

theorem patched_three (T : Nat→Nat→Nat) {s x : Nat} (gap : s+2≤x) (cap : x≤513)
    (table : ∀ n, n≤513 → ∀ k, k≤9 → T k n=evenCount 3 (by decide) k n)
    (cert : intervalTest (tablePatch T 2 s x) 1 3=true) : Dary.CertThird.cell 3 s x := by
  intro hd b hb1 hb3
  have hb : b≤3 := by omega
  have yes := interval_sound cert hb1 (by omega : b<1+3)
  letI : Decidable (Dary.CertLow.patch T 3 2 s x b) := by unfold Dary.CertLow.patch;infer_instance
  have cmp : Dary.CertLow.patch T 3 2 s x b := of_decide_eq_true yes
  unfold Dary.CertLow.patch Dary.CertLow.pair at cmp ⊢
  simp only [table s (by omega) _ (show 2≤9 by decide),table s (by omega) _ (show 2+1≤9 by decide),
    table s (by omega) _ (show 3*2+b≤9 by omega),
    table x cap _ (show 2≤9 by decide),table x cap _ (show 2+1≤9 by decide),
    table x cap _ (show 3*2+b≤9 by omega), table (s+1) (by omega) _ (show 2≤9 by decide),
    table (s+1) (by omega) _ (show 2+1≤9 by decide), table (s+1) (by omega) _ (show 3*2+b≤9 by omega),
    table (x-1) (by omega) _ (show 2≤9 by decide), table (x-1) (by omega) _ (show 2+1≤9 by decide),
    table (x-1) (by omega) _ (show 3*2+b≤9 by omega)] at cmp
  exact cmp

end Dary.Root.Triple
