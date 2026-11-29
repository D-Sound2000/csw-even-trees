import CSW.Growth
import CSW.TargetInduction
import CSW.LeafOperations
import CSW.TableFacts

/-!
Sec. 4–5. Crossing growth, the two errors from within-child copies, and
restoration of the quotient. All inequalities use cross multiplication.
The last step explicitly handles natural subtraction in the normalized gap.
-/

namespace CSW.Growth

open CSW.Exchange

/-- Upper error at the lower target width: only the increment in the
within-child count is needed as an upper bound. -/
theorem lower_width_error {M E A a C c W w : Nat}
    (split : A = C+W) (split' : a = c+(W+w)) (mono : C ≤ c)
    (bound : M*w ≤ E*A) :
    M*(a*C) ≤ M*(A*c) + E*(A*C) := by
  have basic : a*C ≤ A*c + w*C := by
    rw [split, split']
    have grow := Nat.mul_le_mul_left W mono
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm c C]
    omega
  calc
    M*(a*C) ≤ M*(A*c+w*C) := Nat.mul_le_mul_left _ basic
    _ = M*(A*c)+(M*w)*C := by rw [Nat.mul_add]; ac_rfl
    _ ≤ M*(A*c)+(E*A)*C := Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _
    _ = _ := by ac_rfl

/-- Upper error at the higher width. If the crossing part grows at most at
a given rate, the complementary within-child weight limits the error. -/
theorem higher_width_error {M E B b D d W w : Nat}
    (split : B = D+W) (split' : b = d+(W+w)) (mono : D ≤ d)
    (bound : M*((d-D)*W) ≤ E*(B*D)) :
    M*(d*B) ≤ M*(b*D)+E*(B*D) := by
  have step : d*B ≤ b*D + (d-D)*W := by
    have grow : d*W = D*W + (d-D)*W := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [split, split', Nat.mul_add, Nat.add_mul, Nat.add_mul, grow, Nat.mul_comm D W]
    omega
  calc
    M*(d*B) ≤ M*(b*D+(d-D)*W) := Nat.mul_le_mul_left _ step
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left bound _

/-- The two one-sided errors add after restoring the actual quotient.
Crossing order and monotone total growth bound the two coefficients by one. -/
theorem restore_ratio {M E₁ E₂ A a B b C c D d : Nat}
    (first : M*(a*C) ≤ M*(A*c)+E₁*(A*C))
    (second : M*(d*B) ≤ M*(b*D)+E₂*(B*D))
    (cross_order : c*D ≤ C*d) (actual_mono : B ≤ b) :
    M*((a*B)*(C*d)) ≤ M*((A*b)*(c*D)) + (E₁+E₂)*((A*b)*(C*d)) := by
  have h₁ := Nat.mul_le_mul_right (B*d) first
  have h₂ := Nat.mul_le_mul_right (A*c) second
  have b₁ : E₁*(A*C)*(B*d) ≤ E₁*((A*b)*(C*d)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left (E₁*(A*C*d)) actual_mono
  have b₂ : E₂*(B*D)*(A*c) ≤ E₂*((A*b)*(C*d)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left (E₂*A) (Nat.mul_le_mul actual_mono cross_order)
  calc
    M*((a*B)*(C*d)) = M*(a*C)*(B*d) := by ac_rfl
    _ ≤ (M*(A*c)+E₁*(A*C))*(B*d) := h₁
    _ = M*(d*B)*(A*c) + E₁*(A*C)*(B*d) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ (M*(b*D)+E₂*(B*D))*(A*c) + E₁*((A*b)*(C*d)) := Nat.add_le_add h₂ b₁
    _ = M*((A*b)*(c*D)) + (E₂*(B*D)*(A*c) + E₁*((A*b)*(C*d))) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ M*((A*b)*(c*D)) + (E₂*((A*b)*(C*d)) + E₁*((A*b)*(C*d))) :=
      Nat.add_le_add_left (Nat.add_le_add_right b₂ _) _
    _ = _ := by rw [Nat.add_mul]; ac_rfl

/-- Convert the restored products to normalized gaps. The actual determinant
may have either sign: clipping a negative actual gap only relaxes the bound. -/
private theorem clipped_gap {P K E X Y C D : Nat}
    (h : (K*P)*(Y*C) ≤ (K*P)*(X*D)+E*(X*C)) (hd : D ≤ C) :
    K*(C-D)*(X*P) ≤ (K*(X-Y)*P+E*X)*C := by
  have hn : X ≤ Y+(X-Y) := by omega
  have add : D+(C-D) = C := by omega
  have delim := Nat.mul_le_mul_left ((K*P)*C) hn
  have total : (K*P)*(X*C) ≤ (K*P)*(X*D) + E*(X*C) + (K*P)*((X-Y)*C) := by
    calc
      (K*P)*(X*C) = ((K*P)*C)*X := by ac_rfl
      _ ≤ ((K*P)*C)*(Y+(X-Y)) := delim
      _ = (K*P)*(Y*C) + (K*P)*((X-Y)*C) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right h _
  have sum : (K*P)*(X*C) = (K*P)*(X*D)+(K*P)*(X*(C-D)) := by
    conv => lhs; rw [← add]
    rw [Nat.mul_add, Nat.mul_add]
  have last : (K*P)*(X*(C-D)) ≤ E*(X*C)+(K*P)*((X-Y)*C) := by omega
  simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_comm] using last

/-- The powers of two and the deletion average give the first numerator
error on either parity of n. -/
theorem increment_budget {j n m V A w : Nat} (hn : n ≤ 2*(m+1))
    (del : (m+1)*w ≤ j*V) (lift : 2^j*V ≤ 4*A) :
    (n*2^j)*w ≤ (8*j)*A := by
  calc
    (n*2^j)*w = n*(2^j*w) := by ac_rfl
    _ ≤ (2*(m+1))*(2^j*w) := Nat.mul_le_mul_right _ hn
    _ = (2*2^j)*((m+1)*w) := by ac_rfl
    _ ≤ (2*2^j)*(j*V) := Nat.mul_le_mul_left _ del
    _ = (2*j)*(2^j*V) := by ac_rfl
    _ ≤ (2*j)*(4*A) := Nat.mul_le_mul_left _ lift
    _ = _ := by change (2*j)*(4*A) = ((2*4)*j)*A; ac_rfl

/-- The second error uses within-child fraction at most 3 / 2^(j+1). -/
theorem within_budget {j n W B D d : Nat}
    (cap : n*(d-D) ≤ (4*j)*D) (weight : 2^(j+1)*W ≤ 3*B) :
    (n*2^j)*((d-D)*W) ≤ (6*j)*(B*D) := by
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2*((n*2^j)*((d-D)*W)) = (n*(d-D))*(2^(j+1)*W) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ ((4*j)*D)*(3*B) := Nat.mul_le_mul cap weight
    _ = ((4*3)*j)*(B*D) := by ac_rfl
    _ = 2*((6*j)*(B*D)) := by change ((2*6)*j)*(B*D) = _; ac_rfl

/-- A child width at most ceil((j+1)/2) grows by at most 4j/n in the large
host range. This bound follows directly from the deletion inequality. -/
theorem child_cap {j n m t u v : Nat} (hj : 8 ≤ j) (hn : n ≤ 2*(m+1))
    (hm : j ≤ m+1) (ht : 2*t ≤ j+2)
    (del : (m+1-t)*v ≤ (m+1)*u) :
    n*v ≤ (n+4*j)*u := by
  let r := m+1-t
  have hr : 0 < r := by dsimp [r]; omega
  have eq : r+t = m+1 := by dsimp [r]; omega
  have one : 3*t ≤ 2*j := by omega
  have two : n ≤ 2*(3*r) := by omega
  have coef : n*t ≤ (4*j)*r := by
    calc
      n*t ≤ (2*(3*r))*t := Nat.mul_le_mul_right _ two
      _ = (3*t)*(2*r) := by ac_rfl
      _ ≤ (2*j)*(2*r) := Nat.mul_le_mul_right _ one
      _ = _ := by change (2*j)*(2*r) = ((2*2)*j)*r; ac_rfl
  have cnt : n*(m+1) ≤ (n+4*j)*r := by
    rw [← eq, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add_left coef _
  apply Nat.le_of_mul_le_mul_left (c := r) _ hr
  calc
    r*(n*v) = n*(r*v) := by ac_rfl
    _ ≤ n*((m+1)*u) := Nat.mul_le_mul_left _ del
    _ = (n*(m+1))*u := by ac_rfl
    _ ≤ ((n+4*j)*r)*u := Nat.mul_le_mul_right _ cnt
    _ = r*((n+4*j)*u) := by ac_rfl

private theorem cross_table (s n : Nat) :
    Minors.crossing F s n = cross s (table (n/2)) (table ((n+1)/2)) := by
  have ceil : hi s = (s+1)/2 := by unfold hi; omega
  by_cases even : s%2=0
  · have tie : s/2 = (s+1)/2 := by omega
    simp only [Minors.crossing, cross, orientations, lo, ceil, tie, if_pos even, if_true, if_pos rfl, table]
  · have neq : s/2 ≠ (s+1)/2 := by omega
    simp only [Minors.crossing, cross, orientations, lo, ceil, if_neg even, if_neg neq, table]

theorem source_recurrence (s n : Nat) (hn : 2 ≤ n) :
    F s n = F s (n/2) + F s ((n+1)/2) + Minors.crossing F s n := by
  have eq := congrFun (table_split hn) s
  have ceil : hi n = (n+1)/2 := by unfold hi; omega
  simpa only [join, lo, ceil, table, cross_table] using eq

private theorem cross_next (s n : Nat) :
    Minors.crossing F s (n+1) = cross s (table (n/2+1)) (table ((n+1)/2)) := by
  rw [cross_table, cross_comm, show (n+1+1)/2 = n/2+1 by omega]

private theorem scaled_cross {s a b : Nat} {X X' Y : Profile}
    (hl : a*X' (lo s) ≤ b*X (lo s)) (hh : a*X' (hi s) ≤ b*X (hi s)) :
    a*cross s X' Y ≤ b*cross s X Y := by
  have l := Nat.mul_le_mul_right (Y (hi s)) hl
  have h := Nat.mul_le_mul_right (Y (lo s)) hh
  by_cases same : lo s = hi s
  · simpa only [cross, orientations, same, if_pos rfl, Nat.mul_assoc] using l
  · simpa only [cross, orientations, if_neg same, Nat.mul_add, Nat.mul_assoc] using
      Nat.add_le_add l h

private theorem crossing_mono (s n : Nat) :
    Minors.crossing F s n ≤ Minors.crossing F s (n+1) := by
  rw [cross_table, cross_next]
  have child (t : Nat) : 1*table (n/2) t ≤ 1*table (n/2+1) t := by
    simpa only [Nat.one_mul, table] using F_mono_succ (n/2) t
  simpa only [Nat.one_mul] using scaled_cross (Y := table ((n+1)/2))
    (child (lo s)) (child (hi s))

private theorem crossing_cap {j n : Nat} (hj : 8 ≤ j) (hn : 2*j-2 ≤ n)
    (opt : ∀ s, 1 ≤ s → s ≤ j+1 → Optimal s) :
    n*(Minors.crossing F (j+1) (n+1) - Minors.crossing F (j+1) n) ≤
      (4*j)*Minors.crossing F (j+1) n := by
  have child (t : Nat) (ht : 1 ≤ t) (ht' : 2*t ≤ j+2) :
      n*table (n/2+1) t ≤ (n+4*j)*table (n/2) t := by
    apply child_cap (m := n/2) hj (by omega) (by omega) ht'
    exact deletion_average t (n/2) ht (opt t ht (by omega))
  have hl : 1 ≤ lo (j+1) := by unfold lo; omega
  have hh : 1 ≤ hi (j+1) := by unfold hi; omega
  have eq := scaled_cross (Y := table ((n+1)/2))
    (child (lo (j+1)) hl (by unfold lo; omega)) (child (hi (j+1)) hh (by unfold hi; omega))
  rw [← cross_next, ← cross_table, Nat.add_mul] at eq
  rw [Nat.mul_sub]
  omega

private def within (s n : Nat) : Nat := F s (n/2) + F s ((n+1)/2)

private def withinDelta (s n : Nat) : Nat := F s (n/2+1) - F s (n/2)

private theorem row_splits (s n : Nat) (hn : 2 ≤ n) :
    F s n = Minors.crossing F s n + within s n ∧
    F s (n+1) = Minors.crossing F s (n+1) + (within s n + withinDelta s n) := by
  have r₀ := source_recurrence s n hn
  have r₁ := source_recurrence s (n+1) (by omega)
  have mon := F_mono_succ (n/2) s
  rw [show (n+1+1)/2 = n/2+1 by omega] at r₁
  unfold within withinDelta
  omega

private theorem budget_of_lifts {j n : Nat} (hj : 8 ≤ j) (hn : 2*j-2 ≤ n)
    (opt : ∀ s, 1 ≤ s → s ≤ j+1 → Optimal s) :
    (n*2^j)*withinDelta j n ≤ (8*j)*F j n ∧
    2^(j+1)*within (j+1) n ≤ 3*F (j+1) n := by
  let m := n/2
  let e := n%2
  have e1 : e ≤ 1 := by dsimp [e]; omega
  have hpos : 0 < m := by dsimp [m]; omega
  have ne : 2*m+e = n := by dsimp [m,e]; omega
  have hceil : (n+1)/2 = m+e := by dsimp [m,e]; omega
  have lift₁ := partial_lift j m e (by omega) hpos e1 (opt j (by omega) (by omega))
  have both := full_lift (j+1) m e (by omega) hpos e1 (opt (j+1) (by omega) (by omega))
  have lift₂ := partial_lift (j+1) m e (by omega) hpos e1 (opt (j+1) (by omega) (by omega))
  rw [ne] at lift₁ both lift₂
  constructor
  · apply increment_budget (m := m) (V := F j (m+1))
    · dsimp [m]; omega
    · exact deletion_delta_upper j m (by omega) (opt j (by omega) (by omega))
    · have pow : 2^(2-e) ≤ 4 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2-e ≤ 2)
      exact Nat.le_trans lift₁ (Nat.mul_le_mul_right _ pow)
  · change 2^(j+1)*(F (j+1) m + F (j+1) ((n+1)/2)) ≤ 3*F (j+1) n
    rw [hceil, Nat.mul_add]
    have cases2 : e=0 ∨ e=1 := by omega
    rcases cases2 with he | he
    · simp only [he, Nat.add_zero]
      omega
    · rw [he]
      rw [he] at lift₂
      change 2^(j+1)*F (j+1) (m+1) ≤ 2*F (j+1) n at lift₂
      omega

/-- Sec. 5 quotient restoration for the actual balanced-host table. Every
upper estimate comes from the source counting recurrence, monotonicity, and
single-leaf deletion or partial/full cherry expansion of smaller targets. -/
theorem crossing_gap_error (j n : Nat) (hj : 8 ≤ j) (hn : 2*j-2 ≤ n)
    (opt : ∀ s, 1 ≤ s → s ≤ j+1 → Optimal s) :
    Rate.le (gap (Minors.crossing F) j n) (Rate.add (gap F j n) (loss j)) := by
  let A := F j n
  let a := F j (n+1)
  let B := F (j+1) n
  let b := F (j+1) (n+1)
  let C := Minors.crossing F j n
  let c := Minors.crossing F j (n+1)
  let D := Minors.crossing F (j+1) n
  let d := Minors.crossing F (j+1) (n+1)
  have pos : 1 ≤ A*b := Nat.mul_pos (F_positive j n (by omega) (by omega))
    (F_positive (j+1) (n+1) (by omega) (by omega))
  change n*(C*d-D*c)*(max (A*b) 1 * 2^j) ≤ (n*(A*b-B*a)*2^j+(14*j)*max (A*b) 1)*max (C*d) 1
  rw [Nat.max_eq_left pos, Nat.mul_comm B a, Nat.mul_comm D c]
  by_cases positive : c*D < C*d
  · rw [Nat.max_eq_left (by omega : 1 ≤ C*d)]
    have bounds := budget_of_lifts hj hn opt
    have p := row_splits j n (by omega)
    have q := row_splits (j+1) n (by omega)
    have first := lower_width_error p.1 p.2 (crossing_mono j n) bounds.1
    have second := higher_width_error q.1 q.2 (crossing_mono (j+1) n)
      (within_budget (crossing_cap hj hn opt) bounds.2)
    have order : c*D ≤ C*d := by omega
    have restored := restore_ratio first second order (F_mono_succ n (j+1))
    rw [show 8*j+6*j = 14*j by omega] at restored
    exact clipped_gap restored order
  · rw [show C*d-c*D = 0 by omega, Nat.mul_zero, Nat.zero_mul]
    exact Nat.zero_le _

#print axioms restore_ratio
#print axioms crossing_gap_error

end CSW.Growth
