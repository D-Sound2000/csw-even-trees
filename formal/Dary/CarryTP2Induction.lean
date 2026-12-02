import Dary.CarryTP2Dense
import Dary.CertTP2Reduction

namespace Dary.Carry.TP
open Dary.Profile Dary.Root

/-- The finite determinant receipt integrated by CertTP2Families. -/
def Residual := ∀ {d j n : ℕ}, 3≤d → d≤10 → d≤j → j≤20 →
  max (j+1) (d*(j-1))≤n → n<j*j → SparseTP.predicate d j n

/-- The strong and weak total-positivity conclusions of the analytic width
induction, parameterized by the precisely bounded finite checker receipt. -/
theorem below_of_residual (cert : Residual) {d K : ℕ} (hd : 3≤d)
    (prior : EarlierColumns d (by omega) K) (j : ℕ) (hj : 0<j) (hK : j+1<K)
    (n : ℕ) (hn : j+1≤n) : SparseTP.predicate d j n := by
  have hd₂ : 2≤d := by omega
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    have big (cut : (n<d*j-1 ∧ j*j≤n+1) ∨ j*j≤n) : SparseTP.predicate d j n :=
      SparseTP.outside_residual hd₂ hj hn (prior j hj (by omega)) (prior (j+1) (by omega) hK) cut
    by_cases cut : j*j≤n
    · exact big (Or.inr cut)
    have hj₂ : 2≤j := by
      by_contra! h
      have e : j=1 := by omega
      subst j
      omega
    by_cases no : n/d+1<j
    · exact no_within hd hj₂ hn no (fun i hi hlt q hiq => ih i hlt hi (by omega) q hiq)
    have dense : j≤n/d+1 := by omega
    have loc : d*(j-1)≤n := by
      have H := Nat.mul_le_mul_left d (show j-1≤n/d by omega)
      exact H.trans (by simpa [mul_comm] using Nat.div_mul_le_self n d)
    by_cases star : j<d
    · have a := Nat.mul_le_mul_right (j-1) (show j+1≤d by omega)
      have e := Nat.sub_add_cancel (show 1≤j by omega)
      have M := congrArg (fun t=>j*t) e
      simp only [Nat.mul_add,Nat.mul_one] at M
      have E : (j+1)*(j-1)+1=j*j := by rw [Nat.add_mul,Nat.one_mul]; omega
      have fee : j*j≤n+1 := by omega
      have farther : n<d*j-1 := by
        have H := Nat.mul_le_mul_right j (show j+1≤d by omega)
        rw [Nat.add_mul,Nat.one_mul] at H
        omega
      exact big (Or.inl ⟨farther,fee⟩)
    have dj : d≤j := by omega
    have quad : n<2*j*j := by
      have h : j*j≤(2*j)*j := Nat.mul_le_mul_right j (by omega)
      omega
    by_cases finite : d≤10 ∧ j≤20
    · apply SparseTP.original_tp2_families_of_residual cert hd hj₂ (Or.inr ⟨finite.1,dj,finite.2⟩)
        (max_le hn loc) quad (prior j hj (by omega)) (prior (j+1) (by omega) hK)
    let p:=j/d
    let b:=j%d
    have sub : p<j := Nat.div_lt_self hj (by omega)
    have hp : 1≤p := Nat.div_pos dj (by omega)
    have rem := Nat.mod_lt j (by omega : 0<d)
    have je : d*p+b=j := by dsimp [p,b]; have := Nat.mod_add_div j d; omega
    have dp := Nat.mul_le_mul_right p hd
    have hq : p+1≤n/d := by omega
    exact dense_full hd prior p b j n hp rem je hK hn quad dense (by omega)
      (ih p sub hp (by omega) _ hq)

/-- Weak order at every host size, including the two lower support edges. -/
theorem all_weak_of_residual (cert : Residual) {d K : ℕ} (hd : 3≤d)
    (prior : EarlierColumns d (by omega) K) (j : ℕ) (hK : j+1<K) (n : ℕ) :
    let F:=evenCount d (show 2≤d by omega)
    F (j+1) n*F j (n+1)≤F j n*F (j+1) (n+1) := by
  have hd₂ : 2≤d := by omega
  by_cases zero : j=0
  · subst j; simp
  by_cases edge : n<j+1
  · dsimp only; rw [evenCount_past _ _ edge,zero_mul]; exact Nat.zero_le _
  exact weak_of_predicate hd₂ _ _ (below_of_residual cert hd prior j (by omega) hK n (by omega))

end Dary.Carry.TP
