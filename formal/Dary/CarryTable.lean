import Dary.CarryAmplify

/-! The balanced recurrence and its increments on all host sizes, including
    unsupported entries and the star/zero boundary of the numerical table. -/

namespace Dary.Carry
open Dary.Profile

def columnState (C : ℕ → ℕ → ℕ) (p : ℕ) (n : ℕ) := (C p n, C (p+1) n)

def score (C : ℕ → ℕ → ℕ) (k p b : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (C k)).sum + marks (xs.map (columnState C p)) b

theorem sum_append_nat (xs ys : List ℕ) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

theorem sum_replicate_nat (n x : ℕ) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,add_comm]

theorem balancedStep_score (C : ℕ → ℕ → ℕ) (d k n : ℕ) :
    balancedStep d k n (fun i => C i (n/d)) (fun i => C i (n/d+1)) =
    score C k (k/d) (k%d) (capacities d n) := by
  simp [balancedStep,score,capacities,columnState,sum_append_nat,sum_replicate_nat,add_assoc]

theorem capacities_sum (d n : ℕ) (hd : 0 < d) : (capacities d n).sum = n := by
  have hn := Nat.mod_lt n hd
  simp only [capacities,sum_append_nat,sum_replicate_nat]
  have h := Nat.mod_add_div n d
  have hsplit : d - n%d + n%d = d := by omega
  calc
    (d-n%d)*(n/d) + n%d*(n/d+1) = (d-n%d+n%d)*(n/d)+n%d := by ring1
    _ = n := by rw [hsplit]; omega

theorem member_le_sum {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · have := ih h; simp; omega

theorem marks_unsupported (C : ℕ → ℕ → ℕ) (hc : ∀ w n, n < w → C w n = 0)
    (xs : List ℕ) (p b : ℕ) (h : xs.sum < xs.length*p+b) :
    marks (xs.map (columnState C p)) b = 0 := by
  induction xs generalizing b with
  | nil =>
    cases b <;> simp_all
  | cons x xs ih =>
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at h
    cases b with
    | zero =>
      change C p x * marks (xs.map (columnState C p)) 0 = 0
      by_cases hx : x < p
      · rw [hc p x hx,zero_mul]
      · rw [ih 0 (by omega),mul_zero]
    | succ b =>
      change C p x * marks (xs.map (columnState C p)) (b+1) +
        C (p+1) x * marks (xs.map (columnState C p)) b = 0
      have lo : C p x * marks (xs.map (columnState C p)) (b+1) = 0 := by
        by_cases hx : x < p
        · rw [hc p x hx,zero_mul]
        · rw [ih _ (by omega),mul_zero]
      have hi : C (p+1) x * marks (xs.map (columnState C p)) b = 0 := by
        by_cases hx : x < p+1
        · rw [hc _ _ hx,zero_mul]
        · rw [ih b (by omega),mul_zero]
      rw [lo,hi]

theorem map_sum_is_zero {xs : List ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hf x (by simp),ih (fun y hy => hf y (by simp [hy]))]

theorem score_unsupported {d k n : ℕ} (hd : 2 ≤ d) (hn : n < k) :
    score (evenCount d hd) k (k/d) (k%d) (capacities d n) = 0 := by
  have ht : (capacities d n).sum = n := capacities_sum _ _ (by omega)
  have hl := capacities_length d n (by omega : 0 < d)
  have hlen : (capacities d n).sum < (capacities d n).length * (k/d) + k%d := by
    rw [ht,hl,Nat.add_comm, Nat.mod_add_div]
    exact hn
  have within := map_sum_is_zero (xs := capacities d n) (f := evenCount d hd k)
    (fun x hx => evenCount_past _ _ (by have h := member_le_sum hx; omega))
  unfold score
  rw [within,marks_unsupported (evenCount d hd) (fun _ _ h => evenCount_past _ _ h) _ _ _ hlen]

theorem marks_unmarked (h : ℕ) (xs : List (ℕ × ℕ)) (b : ℕ) :
    marks (List.replicate h (1,0) ++ xs) b = marks xs b := by
  induction h generalizing b with
  | zero => simp
  | succ h ih => cases b <;> simp [List.replicate_succ,ih]

theorem score_small {d k n : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ d) :
    score (evenCount d hd) k (k/d) (k%d) (capacities d n) = n.choose k := by
  have c0 := evenCount_past d hd (k := k) (n := 0) (by omega)
  have c1 := evenCount_past d hd (k := k) (n := 1) (by omega)
  by_cases hnd : n < d
  · have kd : k < d := lt_of_le_of_lt hkn hnd
    simp [score,capacities,columnState,Nat.div_eq_of_lt hnd,Nat.mod_eq_of_lt hnd,
      Nat.div_eq_of_lt kd,Nat.mod_eq_of_lt kd,c0,c1,marks_unmarked,marks_replicate,sum_replicate_nat]
    simpa using marks_replicate n k 1 1
  · have ns : n=d := by omega
    subst n
    have dp : 0 < d := by omega
    by_cases kd : k = d
    · subst k
      simp [score,capacities,columnState,Nat.div_self dp,c1,marks_replicate,sum_replicate_nat]
    · have klt : k < d := by omega
      simp [score,capacities,columnState,Nat.div_self dp,c1,Nat.div_eq_of_lt klt,
        Nat.mod_eq_of_lt klt,marks_replicate,sum_replicate_nat]
      simpa using marks_replicate d k 1 1

/-- The literal slot recurrence holds even for n ≤ d and k > n. -/
theorem evenCount_score {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (n : ℕ) :
    evenCount d hd k n = score (evenCount d hd) k (k/d) (k%d) (capacities d n) := by
  by_cases h : n < k
  · rw [evenCount_past d hd h,score_unsupported hd h]
  have hkn : k ≤ n := by omega
  by_cases small : n ≤ d
  · rw [evenCount_star hd hk hkn small, score_small hd hk hkn small]
  rw [evenCount_rec d hd hk hkn (by omega), balancedStep_score]

end Dary.Carry
