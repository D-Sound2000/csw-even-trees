import Dary.CarryStarLocal
import Dary.CarryStarCenter
import Dary.CarryTernaryCenter

namespace Dary.Carry
open Dary.Profile

/-- All three mixed adjacent determinants and all their weighted curvature
bounds below a strictly larger target. The width induction uses a proper
quotient and the inner host induction uses the strict carry quotient. -/
theorem regular_below {d K : ℕ} (hd₃ : 3≤d) (hd : 2≤d) (prior : Root.EarlierColumns d hd K)
    (j : ℕ) (hj : 1≤j) (hK : j+1<K) (m : ℕ) (hm : 0<m) :
    LocalRegular d hd j m := by
  induction j using Nat.strong_induction_on generalizing m with
  | h j byWidth =>
    by_cases one : j=1
    · subst j; exact local_one hd m hm
    have many : 2≤j := by omega
    induction m using Nat.strong_induction_on with
    | h m byHost =>
      rcases host_cases hd m hm with ⟨n,rfl,smaller⟩|⟨a,b,q,he,rfl⟩
      · have old := byHost (n+1) smaller (by omega)
        by_cases star : j<d
        · exact local_star_center hd₃ hd prior j n many star hK old
        have ppos := Nat.div_pos (by omega : d≤j) (by omega : 0<d)
        have sub := Nat.div_lt_self (by omega : 0<j) (by omega : 1<d)
        have e : d*(j/d)+j%d = j := by have := Nat.mod_add_div j d; omega
        have child := byWidth (j/d) sub ppos (by omega) (n+1) (by omega)
        have rem := Nat.mod_lt j (by omega : 0<d)
        by_cases tern : d=3
        · subst d
          have h := ternary_nonstar_center prior (j/3) (j%3) n ppos rem (by rwa [e])
            child (by rwa [e])
          simpa only [e] using h
        · have h := local_nonstar_center (by omega : 4≤d) hd prior (j/d) (j%d) n ppos rem
            (by rwa [e]) child (by rwa [e])
          simpa only [e] using h
      · by_cases star : j<d
        · exact local_star_noncarry hd prior j a b q star many he hK
        have ppos := Nat.div_pos (by omega : d≤j) (by omega : 0<d)
        have e : d*(j/d)+j%d = j := by have := Nat.mod_add_div j d; omega
        have rem := Nat.mod_lt j (by omega : 0<d)
        have h := local_nonstar_noncarry hd prior (j/d) (j%d) a b q ppos rem he (by rwa [e])
        simpa only [e] using h

end Dary.Carry
