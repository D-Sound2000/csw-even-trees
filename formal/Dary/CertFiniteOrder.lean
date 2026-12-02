import Dary.CertLowEnvelope

namespace Dary.CertFiniteOrder
open Dary.CertNormalized (Ratio On)

/-- The cap is above every host-size argument of the two finite comparisons. -/
def limit (d p : Nat) : Nat :=
  max (p+2) (max (max (Dary.CertNormalized.rowStop d p+1) (24*p+1))
    (max (Dary.Terminal.top d p (Dary.CertNormalized.rowStop d p)+2)
      (Dary.CertLow.top d p (24*p)+2)))

def truncate (F : Nat → Nat → Nat) (N : Nat) (j n : Nat) := F j (min n N)

def edgeValues (p n f g fp gp fpp gpp : Nat) : Prop :=
  (p ≤ n → 0 < f) ∧ (p < n → 0 < g) ∧ f ≤ fp ∧ g ≤ gp ∧
  (p ≤ n → Ratio fpp fp fp f) ∧ (p < n → Ratio gpp gp gp g) ∧ Ratio g f gp fp

instance (p n f g fp gp fpp gpp : Nat) : Decidable (edgeValues p n f g fp gp fpp gpp) := by
  unfold edgeValues Ratio; infer_instance

def edge (F : Nat → Nat → Nat) (p n : Nat) : Prop :=
  edgeValues p n (F p n) (F (p+1) n) (F p (n+1)) (F (p+1) (n+1))
    (F p (n+2)) (F (p+1) (n+2))

theorem edge_from_values {F : Nat → Nat → Nat} {p n f g fp gp fpp gpp : Nat}
    (a : F p n = f) (b : F (p+1) n = g)
    (c : F p (n+1) = fp) (d : F (p+1) (n+1) = gp)
    (e : F p (n+2) = fpp) (h : F (p+1) (n+2) = gpp)
    (arith : edgeValues p n f g fp gp fpp gpp) : edge F p n := by
  simpa only [edge,a,b,c,d,e,h] using arith

private theorem extend {F : Nat → Nat → Nat} {p N : Nat} (pN : p < N)
    (verified : On (edge (truncate F N) p) 0 (N+1)) :
    ∀ n, edge (truncate F N) p n := by
  intro n
  by_cases above : n ≤ N
  · exact verified n (Nat.zero_le _) (by omega)
  have final := verified N (Nat.zero_le _) (by omega)
  have f := final.1 pN.le
  have g := final.2.1 pN
  simp only [truncate, Nat.min_self] at f g
  simp only [edge,edgeValues,truncate,Nat.min_eq_right (by omega : N ≤ n),
    Nat.min_eq_right (by omega : N ≤ n+1), Nat.min_eq_right (by omega : N ≤ n+2)]
  exact ⟨fun _ => f, fun _ => g, Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _, Nat.le_refl _⟩

private theorem transR {a b c d e f : Nat} (u : Ratio a b c d) (v : Ratio c d e f)
    (hd : 0 < d) : Ratio a b e f := by
  unfold Ratio at *
  apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
  calc
    d*(a*f) = f*(a*d) := by ring1
    _ ≤ f*(c*b) := Nat.mul_le_mul_left _ u
    _ = b*(c*f) := by ring1
    _ ≤ b*(e*d) := Nat.mul_le_mul_left _ v
    _ = d*(e*b) := by ring1

/-- Below the supported interval the high column vanishes. This avoids
attempting to cancel a zero denominator during the induction on widths. -/
theorem order {F : Nat → Nat → Nat} {p N : Nat} (pN : p < N)
    (missing : ∀ n, n < p → F (p+1) n = 0)
    (verified : On (edge (truncate F N) p) 0 (N+1)) :
    CertLow.Order (truncate F N) p := by
  let f := truncate F N
  have allEdges : ∀ n, edge f p n := extend pN verified
  refine ⟨fun n h => (allEdges n).1 h,fun n h => (allEdges n).2.1 h,
    monotone_nat_of_le_succ (fun n => (allEdges n).2.2.1),
    monotone_nat_of_le_succ (fun n => (allEdges n).2.2.2.1),?_,?_,?_⟩
  · intro u v pu uv
    induction v,uv using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ v uv ih => exact transR ((allEdges v).2.2.2.2.1 (by omega)) ih ((allEdges v).1 (by omega))
  · intro u v pu uv
    induction v,uv using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ v uv ih => exact transR ((allEdges v).2.2.2.2.2.1 (by omega)) ih ((allEdges v).2.1 (by omega))
  · intro u v uv
    by_cases small : u < p
    · have zero : truncate F N (p+1) u = 0 := by
        simp only [truncate,Nat.min_eq_left (by omega : u ≤ N),missing u small]
      simp [Ratio,zero]
    induction v,uv using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ v uv ih => exact transR ih (allEdges v).2.2.2.2.2.2 ((allEdges v).1 (by omega))

theorem normalized_order {F : Nat → Nat → Nat} {j : Nat} (h : CertLow.Order F j) :
    CertNormalized.OrderedBand F j :=
  ⟨fun n hn => h.low_pos n hn.le, h.high_pos, fun u v hu hv => h.low_growth u v hu.le hv,
    h.high_growth, fun u v _ hv => h.widths u v hv⟩

def profile (d p : Nat) (hd : 2 ≤ d) := truncate (Profile.evenCount d hd) (limit d p)

def column (d p : Nat) := ∀ hd : 2 ≤ d, On (edge (profile d p hd) p) 0 (limit d p+1)
def first (d : Nat) := if d=3 then 8 else 3
def degree (d : Nat) := On (column d) (first d) (d*CertNormalized.digitLo d)

theorem certified_order {d p : Nat} (hd : 2 ≤ d) (cert : column d p) : CertLow.Order (profile d p hd) p := by
  apply order (F:=Profile.evenCount d hd) (N:=limit d p)
  · exact lt_of_lt_of_le (by omega : p<p+2) (Nat.le_max_left _ _)
  · intro n hn
    exact Profile.evenCount_past d hd (by omega)
  · exact cert hd

end Dary.CertFiniteOrder
