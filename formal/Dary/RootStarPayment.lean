import Dary.RootStarAlgebra

namespace Dary.Root.Star

/-- Star count when each actual branch has already been replaced by its optimal even tree. -/
def objective (F : Nat → Nat) (k : Nat) (xs : List Nat) : Nat :=
  (xs.map F).sum + elem k xs

theorem objective_perm {F : Nat → Nat} {k : Nat} {xs ys : List Nat} (h : xs.Perm ys) :
    objective F k xs = objective F k ys :=
  congrArg₂ (· + ·) (natSum_perm (h.map F)) (elem_perm k h)

theorem lost_transfer {F U : Nat → Nat} (hF : ∀ n, F (n+1) = F n + U n)
    {s x k : Nat} (hs : s ≤ x) (mid : List Nat)
    (hl : objective F (k+2) ((s+1) :: x :: mid) <
      objective F (k+2) (s :: (x+1) :: mid)) :
    U s + (x-s)*elem k mid < U x := by
  unfold objective at hl
  simp only [List.map_cons, List.sum_cons, hF s, hF x, transfer_identity s x k mid hs] at hl
  omega

/-- Summing a uniform local second-difference bound. -/
theorem telescoping_ceiling {U : Nat → Nat} {s x C : Nat} (hsx : s ≤ x)
    (h : ∀ j, s ≤ j → j < x → U (j+1) ≤ U j + C) :
    U x ≤ U s + (x-s)*C := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hsx
  have hh : ∀ i ≤ a, U (s+i) ≤ U s + i*C := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hyp := ih (by omega)
      have hstep := h (s+i) (by omega) (by omega)
      simp only [Nat.succ_mul, Nat.add_assoc] at *
      omega
  simpa using hh a le_rfl

/-- A losing transfer forces separation of the extremes. The curvature
condition is local and only used for internal points of the interval. -/
theorem separation_of_loss {F U : Nat → Nat} (hF : ∀ n, F (n+1) = F n + U n)
    {s x k d : Nat} (hsx : s ≤ x) (mid : List Nat)
    (hmin : ∀ a ∈ mid, s ≤ a)
    (hcurv : ∀ j, s ≤ j → j < x → j ≤ d*s →
       U (j+1) ≤ U j + mid.length.choose k * s^k)
    (hl : objective F (k+2) ((s+1) :: x :: mid) <
      objective F (k+2) (s :: (x+1) :: mid)) :
    d*s+2 ≤ x := by
  by_contra hn
  have htel := telescoping_ceiling hsx
    (fun j hsj hjx => hcurv j hsj hjx (by omega))
  have hel := Nat.mul_le_mul_left (x-s) (elem_lower k s mid hmin)
  have hlose := lost_transfer hF hsx mid hl
  omega

theorem pay_lost_transfer {F U : Nat → Nat} (hF : ∀ n, F (n+1) = F n + U n)
    {s x k d : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hsx : s ≤ x) (mid : List Nat)
    (hmin : ∀ a ∈ mid, s ≤ a) (hU : U x ≤ U (x+1))
    (hcurv : ∀ j, s ≤ j → j < x → j ≤ d*s →
      U (j+1) ≤ U j + mid.length.choose k * s^k)
    (hl : objective F (k+2) ((s+1) :: x :: mid) <
      objective F (k+2) (s :: (x+1) :: mid)) :
    (x+1)*elem (k+1) (s :: mid) ≤ (s :: mid).sum * U (x+1) := by
  have hsep := separation_of_loss hF hsx mid hmin hcurv hl
  have h2s : 2*s ≤ d*s := Nat.mul_le_mul_right s hd
  have hfac : x+1 ≤ 2*(x-s) := by omega
  have hks : 2*(x-s) ≤ (k+1)*(x-s) := Nat.mul_le_mul_right _ (by omega)
  have hcross := lost_transfer hF hsx mid hl
  apply max_payment hmin
  calc
    (x+1)*elem k mid ≤ ((k+1)*(x-s))*elem k mid :=
      Nat.mul_le_mul_right _ (hfac.trans hks)
    _ = (k+1)*((x-s)*elem k mid) := Nat.mul_assoc _ _ _
    _ ≤ (k+1)*U (x+1) := Nat.mul_le_mul_left _ (by omega)

/-- If an interiorizing transfer loses score, the bounded curvature, deletion
count, and superadditive forward increment already give the desired upper bound. -/
theorem dominate_lost_transfer {F U : Nat → Nat} (hF : ∀ n, F (n+1) = F n + U n)
    {s x k d : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hsx : s ≤ x) (mid : List Nat)
    (hmin : ∀ a ∈ mid, s ≤ a) (hU : U x ≤ U (x+1))
    (hcurv : ∀ j, s ≤ j → j < x → j ≤ d*s →
      U (j+1) ≤ U j + mid.length.choose k * s^k)
    (hl : objective F (k+2) ((s+1) :: x :: mid) <
      objective F (k+2) (s :: (x+1) :: mid))
    (hsmall : objective F (k+2) (s :: mid) ≤ F (s :: mid).sum)
    (hinc : F (x+1) + F (s :: mid).sum + (s :: mid).sum*U (x+1) ≤
      F ((x+1)+(s :: mid).sum)) :
    objective F (k+2) ((x+1) :: s :: mid) ≤ F ((x+1)+(s :: mid).sum) := by
  have hp := pay_lost_transfer hF hd hk hsx mid hmin hU hcurv hl
  change (((x+1) :: s :: mid).map F).sum + elem (k+2) ((x+1) :: s :: mid) ≤ _
  simp only [List.map_cons, List.sum_cons, elem_cons]
  unfold objective at hsmall
  simp only [List.map_cons, List.sum_cons, elem_cons] at hsmall hp hinc
  omega

end Dary.Root.Star
