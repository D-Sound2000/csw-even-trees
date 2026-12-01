import Dary.CertLow

namespace Dary.CertLow
open Dary.Root.DirectLow Dary.Profile

/-- The exceptional LOW cells yield a comparison of leaf-subset counts for
each choice of the untouched even subtrees and every admissible residue. -/
theorem source_of_patch {m p b s x : Nat} (hd : 2 ≤ m+2) (hb : b < m+2)
    (hp : 0 < p) (hs : 0 < s) (hx : 1 < x) (y : Fin m → Nat) (hy : ∀ i, 0 < y i)
    (hmid : ∀ i, evenCount (m+2) hd p s ≤ evenCount (m+2) hd p (y i) ∧
      evenCount (m+2) hd (p+1) s ≤ evenCount (m+2) hd (p+1) (y i))
    (cert : patch (evenCount (m+2) hd) (m+2) p s x b) :
    copies (evenTree (m+2) ((m+2)*p+b) hd (by nlinarith))
      (.node (m+2) (twoChildren (evenTree (m+2) s hd hs) (evenTree (m+2) x hd (by omega))
        (fun i => evenTree (m+2) (y i) hd (hy i)))) ≤
    copies (evenTree (m+2) ((m+2)*p+b) hd (by nlinarith))
      (.node (m+2) (twoChildren (evenTree (m+2) (s+1) hd (by omega))
        (evenTree (m+2) (x-1) hd (by omega)) (fun i => evenTree (m+2) (y i) hd (hy i)))) := by
  let F := evenCount (m+2) hd
  let k := (m+2)*p+b
  have div : k/(m+2)=p := by
    dsimp [k]
    rw [Nat.mul_comm (m+2) p, Nat.add_comm]
    simp [Nat.add_mul_div_right, Nat.div_eq_of_lt hb]
  have rem : k%(m+2)=b := by
    dsimp [k]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have rows : ∀ n, numericRow (m+2) hd k n = pair F p n := by simp [numericRow,div,pair,F]
  have hk : 2 ≤ k := by dsimp [k]; nlinarith
  rcases cert with ⟨cost0,cost1,cost2,pay⟩
  let D := naturalDelta (pair F p s) (pair F p x) (pair F p (s+1)) (pair F p (x-1))
  apply certified_even_transfer hd hk hs hx y hy D
  · simp only [rows]
    exact adds_of_nonnegative _ _ _ _ cost0 cost1 cost2
  · simpa only [rows,pair,F] using hmid
  · simpa only [rows, rem, Nat.add_sub_cancel, D, F, k] using pay

end Dary.CertLow
