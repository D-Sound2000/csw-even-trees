import Dary.CarryIncrement

namespace Dary.Carry
open Dary.Profile

theorem replicate_forall₂ (n : ℕ) {α β : Type*} {R : α → β → Prop} {x : α} {y : β}
    (h : R x y) : List.Forall₂ R (List.replicate n x) (List.replicate n y) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons h ih

theorem append_forall₂ {α β : Type*} {R : α → β → Prop} {xs ys xs' ys'}
    (h : List.Forall₂ R xs xs') (g : List.Forall₂ R ys ys') :
    List.Forall₂ R (xs++ys) (xs'++ys') := by
  induction h with
  | nil => exact g
  | cons a _ ih => exact .cons a ih

private theorem replicate_snoc {α} (n : ℕ) (x : α) :
    List.replicate (n+1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change List.replicate (n+1+1) x = List.replicate (n+1) x ++ [x]
    rw [List.replicate_succ (n:=n+1),List.replicate_succ (n:=n)]
    exact congrArg (List.cons x) (by simpa only [List.replicate_succ (n:=n)] using ih)

theorem siblings_next {d : ℕ} (hd : 0 < d) (n : ℕ) :
    List.Forall₂ (·≤·) (siblings d n) (siblings d (n+1)) := by
  rcases step_residue d n hd with ⟨hq,hr,h⟩ | ⟨hq,hr,h⟩
  · unfold siblings
    rw [hr,hq,show d-1-n%d=(d-1-(n%d+1))+1 by omega,replicate_snoc,
      List.replicate_succ (n:=n%d),List.append_assoc]
    exact append_forall₂ (replicate_forall₂ _ (le_refl _)) (.cons (by omega)
      (replicate_forall₂ _ (le_refl _)))
  · unfold siblings
    rw [hq,hr,show d-1-n%d=0 by omega]
    simp only [Nat.sub_zero,List.replicate_zero,List.nil_append,List.append_nil]
    rw [show d-1=n%d by omega]
    exact replicate_forall₂ _ (le_refl _)

theorem state_forall₂ {C : ℕ → ℕ → ℕ} (mono : ∀ w a b, a ≤ b → C w a ≤ C w b)
    (p : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (·≤·) xs ys) :
    List.Forall₂ (fun a b : ℕ×ℕ => a.1≤b.1 ∧ a.2≤b.2)
      (xs.map (columnState C p)) (ys.map (columnState C p)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨mono _ _ _ h, mono _ _ _ h⟩ ih

/-- Every balanced count column has increasing first differences. No target
    extremality, clone estimate or finite certificate is assumed. -/
theorem evenCount_increment_mono_step {d : ℕ} (hd : 2≤d) (n k : ℕ) :
    increment (evenCount d hd) k n ≤ increment (evenCount d hd) k (n+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases k with _ | (_ | j)
    · simp [increment]
    · simp [increment]
    · by_cases hn : n=0
      · subst n
        simp [increment,evenCount_past d hd (k:=j+2) (n:=0) (by omega),
          evenCount_past d hd (k:=j+2) (n:=1) (by omega)]
      have small := Nat.div_lt_self (show 0<n by omega) (by omega : 1<d)
      have qmon (w : ℕ) : increment (evenCount d hd) w (n/d) ≤
          increment (evenCount d hd) w ((n+1)/d) := by
        rcases step_residue d n (by omega) with ⟨hq,_,_⟩ | ⟨hq,_,_⟩
        · rw [hq]
        · rw [hq]; exact ih _ small w
      rw [evenCount_increment hd (by omega : 2≤j+2) n,
        evenCount_increment hd (by omega : 2≤j+2) (n+1)]
      exact Nat.add_le_add (qmon _) (marks_monotone (.cons ⟨qmon _,qmon _⟩
        (state_forall₂ (C:=evenCount d hd) (fun w _ _ h => evenCount_mono hd w h) ((j+2)/d) (siblings_next (d:=d) (by omega) n))) _)

theorem evenCount_increment_mono {d : ℕ} (hd : 2≤d) (k : ℕ) {a b : ℕ} (h : a≤b) :
    increment (evenCount d hd) k a ≤ increment (evenCount d hd) k b := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact le_trans ih (evenCount_increment_mono_step hd n k)

theorem telescoped_increment {d : ℕ} (hd : 2≤d) (k a : ℕ) :
    evenCount d hd k a + increment (evenCount d hd) k a = evenCount d hd k (a+1) := by
  have := evenCount_mono_step hd a k
  unfold increment
  omega

theorem evenCount_superadd {d k : ℕ} (hd : 2≤d) (hk : 1≤k) (a b : ℕ) :
    evenCount d hd k a + evenCount d hd k b ≤ evenCount d hd k (a+b) := by
  induction b with
  | zero => simp [evenCount_past d hd (k:=k) (n:=0) (by omega)]
  | succ b ih =>
    rw [←telescoped_increment hd k b, show a+(b+1)=(a+b)+1 by omega,
      ←telescoped_increment hd k (a+b)]
    have := evenCount_increment_mono hd k (show b≤a+b by omega)
    omega

end Dary.Carry