import Dary.CarryTable

namespace Dary.Carry
open Dary.Profile

def siblings (d n : ℕ) :=
  List.replicate (d-1-n%d) (n/d) ++ List.replicate (n%d) (n/d+1)

theorem siblings_length (d n : ℕ) (hd : 0 < d) :
    (siblings d n).length = d-1 := by
  have := Nat.mod_lt n hd
  simp [siblings]
  omega

theorem capacities_split (d n : ℕ) (hd : 0 < d) :
    capacities d n = n/d :: siblings d n := by
  have hr := Nat.mod_lt n hd
  unfold capacities siblings
  rw [show d-n%d=(d-1-n%d)+1 by omega,List.replicate_succ]
  rfl

theorem perm_middle_nat (x : ℕ) (ys zs : List ℕ) :
    (ys ++ x::zs).Perm (x::ys++zs) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem quotient_remainder (d q r : ℕ) (hd : 0 < d) (hr : r < d) :
    (d*q+r)/d=q ∧ (d*q+r)%d=r := by
  rw [Nat.add_comm (d*q) r]
  simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hr,Nat.add_mod,Nat.mod_eq_of_lt hr,hd]

theorem step_residue (d n : ℕ) (hd : 0 < d) :
    ((n+1)/d=n/d ∧ (n+1)%d=n%d+1 ∧ n%d+1<d) ∨
    ((n+1)/d=n/d+1 ∧ (n+1)%d=0 ∧ n%d+1=d) := by
  have hr := Nat.mod_lt n hd
  have hn := Nat.mod_add_div n d
  by_cases h : n%d+1 < d
  · left
    have e : n+1=d*(n/d)+(n%d+1) := by omega
    have qr := quotient_remainder d (n/d) (n%d+1) hd h
    exact ⟨e ▸ qr.1,e ▸ qr.2,h⟩
  · right
    have h' : n%d+1=d := by omega
    have e : n+1=d*(n/d+1)+0 := by rw [Nat.mul_add,Nat.mul_one]; omega
    have qr := quotient_remainder d (n/d+1) 0 hd hd
    exact ⟨e ▸ qr.1,e ▸ qr.2,h'⟩

theorem capacities_next_split (d n : ℕ) (hd : 0 < d) :
    (capacities d (n+1)).Perm ((n/d+1)::siblings d n) := by
  rcases step_residue d n hd with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · unfold capacities siblings
    rw [hq,hr,show d-(n%d+1)=d-1-n%d by omega,List.replicate_succ]
    exact perm_middle_nat _ _ _
  · unfold capacities siblings
    rw [hq,hr,show d-1-n%d=0 by omega]
    simp only [Nat.sub_zero,List.replicate_zero,List.nil_append,List.append_nil]
    have e : List.replicate d (n/d+1) = List.replicate (n%d+1) (n/d+1) :=
      congrArg (fun t => List.replicate t (n/d+1)) h.symm
    rw [e,List.replicate_succ]

theorem sum_perm_nat {xs ys : List ℕ} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem score_perm (C : ℕ→ℕ→ℕ) (k p b : ℕ) {xs ys : List ℕ} (h : xs.Perm ys) :
    score C k p b xs = score C k p b ys := by
  unfold score
  rw [sum_perm_nat (h.map _),marks_perm (h.map _)]

theorem score_head_mono {C : ℕ→ℕ→ℕ} (k p b : ℕ) (xs : List ℕ) (q : ℕ)
    (hk : C k q ≤C k (q+1)) (hp : C p q≤C p (q+1)) (hg : C (p+1) q≤C (p+1) (q+1)) :
    score C k p b (q::xs) ≤ score C k p b ((q+1)::xs) := by
  cases b <;> simp only [score,List.map_cons,List.sum_cons,columnState,marks_cons_zero,marks_cons_succ]
  · exact Nat.add_le_add (Nat.add_le_add_right hk _) (Nat.mul_le_mul_right _ hp)
  · exact Nat.add_le_add (Nat.add_le_add_right hk _)
      (Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hg))

theorem evenCount_mono_step {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (k : ℕ) :
    evenCount d hd k n ≤ evenCount d hd k (n+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases k with _ | (_ | j)
    · simp
    · simp
    · by_cases hn : n=0
      · subst n; rw [evenCount_past d hd (n:=0) (k:=j+2) (by omega)]; exact Nat.zero_le _
      have hq := Nat.div_lt_self (show 0<n by omega) (by omega : 1<d)
      rw [evenCount_score hd (by omega : 2 ≤j+2),evenCount_score hd (by omega : 2 ≤j+2),
        capacities_split d n (by omega),score_perm _ _ _ _ (capacities_next_split d n (by omega))]
      exact score_head_mono _ _ _ _ _ (ih _ hq _) (ih _ hq _) (ih _ hq _)

theorem evenCount_mono {d : ℕ} (hd : 2≤d) (k : ℕ) {a b : ℕ} (h : a≤b) :
    evenCount d hd k a ≤ evenCount d hd k b := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact le_trans ih (evenCount_mono_step hd n k)

def increment (C : ℕ→ℕ→ℕ) (k n : ℕ) := C k (n+1)-C k n

theorem score_add_increment {C : ℕ→ℕ→ℕ} (k p b : ℕ) (xs : List ℕ) (q : ℕ)
    (hk : C k q≤C k (q+1)) (hp : C p q≤C p (q+1)) (hg : C (p+1) q≤C (p+1) (q+1)) :
    score C k p b ((q+1)::xs) = score C k p b (q::xs) + increment C k q +
      marks ((increment C p q,increment C (p+1) q)::xs.map (columnState C p)) b := by
  have eq (w : ℕ) (h : C w q ≤ C w (q+1)) : C w (q+1)=C w q+increment C w q := by
    unfold increment
    omega
  cases b <;> simp only [score,List.map_cons,List.sum_cons,columnState,marks_cons_zero,marks_cons_succ]
  · rw [eq k hk,eq p hp]
    ring1
  · rw [eq k hk,eq p hp,eq (p+1) hg]
    ring1

theorem evenCount_increment {d k : ℕ} (hd : 2≤d) (hk : 2≤k) (n : ℕ) :
    increment (evenCount d hd) k n =
    increment (evenCount d hd) k (n/d) +
    marks ((increment (evenCount d hd) (k/d) (n/d),
      increment (evenCount d hd) (k/d+1) (n/d)) ::
      (siblings d n).map (columnState (evenCount d hd) (k/d))) (k%d) := by
  unfold increment at ⊢
  rw [evenCount_score hd hk (n+1),evenCount_score hd hk n,
    score_perm _ _ _ _ (capacities_next_split d n (by omega)), capacities_split d n (by omega),
    score_add_increment _ _ _ _ _ (evenCount_mono_step hd _ _) (evenCount_mono_step hd _ _)
      (evenCount_mono_step hd _ _)]
  unfold increment
  omega

end Dary.Carry