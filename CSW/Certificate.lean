import Init
import CSW.SeedData

namespace CSW.Certificate

abbrev Table := Nat → Nat → Nat

/-- With a positive non-leaf target and host, the two unordered orientations
coincide precisely for an even target size. Pattern index comes first. -/
def step (f : Table) (s n : Nat) : Nat :=
  if s = 0 ∨ n = 0 then 0 else
  if s = 1 then n else
  if n = 1 then 0 else
  let a := n / 2
  let b := n - a
  let p := s / 2
  let q := s - p
  f s a + f s b + f p a * f q b + (if p = q then 0 else f q a * f p b)

def witness (s n : Nat) : Nat := (seedRows.getD n #[]).getD s 0

/-- Cross-multiplied half-gap. The positive denominator is an explicit conjunct. -/
def HalfGap (f : Table) (j n : Nat) : Prop :=
  let d := f j n * f (j+1) (n+1)
  let e := f j (n+1) * f (j+1) n
  0 < d ∧ 2*n*e + d ≤ 2*n*d

instance (f : Table) (j n : Nat) : Decidable (HalfGap f j n) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem witness_step : ∀ (s : Fin 9) (n : Fin 99),
    witness s.val n.val = step witness s.val n.val := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem witness_gap : ∀ (j : Fin 8) (n : Fin 98),
    2 ≤ j.val → j.val ≤ n.val → n.val < 2*j.val*j.val → HalfGap witness j.val n.val := by decide

theorem step_congr {f g : Table} (s n : Nat)
    (ih : ∀ (t m : Nat), t ≤ s → m < n → f t m = g t m) :
    step f s n = step g s n := by
  by_cases h0 : s = 0 ∨ n = 0
  · simp [step, h0]
  by_cases hs : s = 1
  · simp [step, h0, hs]
  by_cases hn : n = 1
  · simp [step, h0, hs, hn]
  have ha : n / 2 < n := by omega
  have hb : n - n / 2 < n := by omega
  have hp : s / 2 ≤ s := by omega
  have hq : s - s / 2 ≤ s := by omega
  simp only [step, if_neg h0, if_neg hs, if_neg hn,
    ih s _ (Nat.le_refl _) ha, ih s _ (Nat.le_refl _) hb,
    ih _ _ hp ha, ih _ _ hp hb, ih _ _ hq ha, ih _ _ hq hb]

theorem agree {f : Table} (hf : ∀ s n, f s n = step f s n)
    (n : Nat) : n < 99 → ∀ s, s < 9 → f s n = witness s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn s hs
    calc
      f s n = step f s n := hf s n
      _ = step witness s n := step_congr s n (by
        intro t m ht hm
        exact ih m hm (Nat.lt_trans hm hn) t (by omega))
      _ = witness s n := (witness_step ⟨s,hs⟩ ⟨n,hn⟩).symm

theorem certified_half_gap {f : Table} (hf : ∀ s n, f s n = step f s n)
    (j n : Nat) (hj : 2 ≤ j) (hcap : j ≤ 7) (hjn : j ≤ n)
    (hn : n < 2*j*j) : HalfGap f j n := by
  have h98 : 2*j*j ≤ 98 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcap) hcap
  have hn98 : n < 98 := Nat.lt_of_lt_of_le hn h98
  have w := witness_gap ⟨j,by omega⟩ ⟨n,hn98⟩ hj hjn hn
  unfold HalfGap at w ⊢
  simpa only [agree hf n (by omega) j (by omega),
    agree hf (n+1) (by omega) (j+1) (by omega), agree hf (n+1) (by omega) j (by omega),
    agree hf n (by omega) (j+1) (by omega)] using w

end CSW.Certificate
