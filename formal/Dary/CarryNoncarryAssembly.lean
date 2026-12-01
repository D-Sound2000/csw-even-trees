import Dary.CarryNewton
import Dary.CarryNoncarry
import Dary.CarryMarkGeometry

namespace Dary.Carry

/-- A noncarry root has a linear contribution from the contained copies. -/
def noncarryWindow (l b : ℚ) (c : Window) : Window :=
  ⟨l-b+c.prev,l+c.now,l+b+c.next⟩

theorem noncarry_expansion (k : Degree) (l b : Bool → ℚ) (c : Bool → Window) :
    detCoeff k (fun i => noncarryWindow (l i) (b i) (c i)) =
    detCoeff k c + conv k b b +
    pairs k (fun i j => l i*(2*(c j).now-(c j).prev-(c j).next) +
      b i*((c j).next-(c j).prev)) := by
  cases k <;> simp only [detCoeff,pairs,conv,noncarryWindow] <;> ring1

/-- All three adjacent determinants pay the exact second difference
once each exceptional high slot pays its own scalar mixed correction. -/
theorem noncarry_determinants (l b : Bool → ℚ) (c : Bool → Window)
    (hl : ∀ i, b i ≤ l i) (hb : ∀ i, 0 ≤ b i)
    (hn : ∀ i, 0 ≤ (c i).prev) (hm : ∀ i, (c i).prev ≤ (c i).now)
    (hp : ∀ i, (c i).now ≤ (c i).next)
    (hd : ∀ k, 0 ≤ detCoeff k c)
    (hchange : ∀ i j, (l i-b i)*(c j).next ≤ (l i+b i)*(c j).now)
    (k : Degree) :
    conv k b b ≤ detCoeff k (fun i => noncarryWindow (l i) (b i) (c i)) := by
  have scalar (i : Bool) : (c i).prev*(c i).next ≤ (c i).now^2 := by
    cases i
    · have h := hd .zero
      simpa only [detCoeff,conv,pairs,sub_nonneg,pow_two] using h
    · have h := hd .two
      simpa only [detCoeff,conv,pairs,sub_nonneg,pow_two] using h
  have pay := pairs_nonneg k (fun i j => noncarry_mixed_correction
    (hl i) (hb i) (hn j) (hm j) (hp j) (scalar j) (hchange i j))
  rw [noncarry_expansion]
  linarith only [pay,hd k]

end Dary.Carry
