import Dary.CarryTernaryCenter
import Dary.RootReduction

namespace FreshTernaryReview
open Dary Dary.Carry Dary.Profile

-- A generic independently arranged proof of the whole amplification.
example (F : ℕ → ℕ) (i s q : ℕ) (room : s+s ≤ q)
    (mono : Monotone F) (tangent : F s + s*(F (s+1) - F s) ≤ F (s+s))
    (clone : (s+i)*F s ≤ s*F (s+1)) : (i+1)*F s ≤ F q := by
  have e : F (s+1) = F s + (F (s+1)-F s) := by
    have hm : F s ≤ F (s+1) := mono (by omega : s ≤ s+1)
    omega
  rw [Nat.add_mul, e, Nat.mul_add] at clone
  rw [Nat.add_mul, Nat.one_mul]
  have := mono room
  omega

-- Small static slots and the sharp first-column obstruction to uniform gain.
example : staticCap 3 0 = [0] ∧ staticCap 3 1 = [0] ∧
    staticCap 3 2 = [1] ∧ staticCap 3 5 = [2] := by decide
example : ¬ (5*evenCount 3 (by decide) 1 1 ≤ 2*evenCount 3 (by decide) 1 2) := by simp
example : 5*evenCount 3 (by decide) 1 2 = 2*evenCount 3 (by decide) 1 5 := by simp

-- The intended nonstar induction signature includes the genuine predecessor
-- hypothesis and both decreasing local hypotheses.
example {K p c q : ℕ} (hp : p≥1) (hc : c<3) (hq : 0<q) (hk : 3*p+c+1<K)
    (prev : Root.EarlierColumns 3 (by decide) K)
    (h1 : LocalRegular 3 (by decide) p q)
    (h2 : LocalRegular 3 (by decide) (3*p+c) q) :
    LocalRegular 3 (by decide) (3*p+c) (3*q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  exact ternary_nonstar_center prev p c n hp hc hk h1 h2

-- A separate spelling of the source-level count claim, including all hosts.
example : (∀ (d k n : ℕ) (hd : 2≤d) (hk : 0<k) (hkn : k≤n)
    (t : Tree), Arity d t → leaves t=n →
      copies (evenTree d k hd hk) t ≤
      copies (evenTree d k hd hk) (evenTree d n hd (lt_of_lt_of_le hk hkn))) ↔
    ∀ d (hd : 2≤d), Root.PartitionCriterion d hd := by
  rw [← Root.finiteExtremality_iff_partitions]
  constructor
  · intro h d n k hd hk hkn
    exact h d k n hd hk hkn
  · intro h d k n hd hk hkn
    exact h d n k hd hk hkn

#print axioms Dary.Carry.ternary_nonstar_center
#print axioms Dary.Root.finiteExtremality_iff_partitions
end FreshTernaryReview
