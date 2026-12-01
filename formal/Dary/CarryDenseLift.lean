import Dary.CarryDenseOrder

namespace Dary.Carry.Dense
open Profile

def lin (c : ℤ→ℚ) (i : ℤ) (a : ℚ×ℚ) := a.1*c i+a.2*c (i-1)

/-- The two changing slots and both adjacent mark degrees. The individual
asymmetric term with a high mark on the smaller slot has its own sign. -/
theorem lift_coeff {L H : ℤ→ℚ} (ord : Ordered L H) (r : ℤ) (u U v V : ℚ×ℚ)
    (d0 : U.1*v.1≤u.1*V.1) (d2 : U.2*v.2≤u.2*V.2)
    (d1 : U.1*v.2+U.2*v.1≤u.1*V.2+u.2*V.1) (d01 : U.1*v.2≤u.1*V.2) :
    lin H r U *lin L r v≤lin H r u*lin L r V ∧
    lin H (r+1) U*lin L r v+lin H r U*lin L (r+1) v≤
      lin H (r+1) u*lin L r V+lin H r u*lin L (r+1) V ∧
    lin H (r+1) U*lin L (r+1) v≤lin H (r+1) u*lin L (r+1) V := by
  have pos (i j : ℤ) := mul_nonneg ((ord.low i).trans (ord.mono i)) (ord.low j)
  have pay (a b c e : ℚ) (aa : 0≤a) (bb : 0≤b) (cc : 0≤c) (ce : c≤e) :
      0 ≤ a*(u.1*V.1-U.1*v.1)+b*(u.2*V.2-U.2*v.2)+
        e*(u.1*V.2-U.1*v.2)+c*(u.2*V.1-U.2*v.1) := by
    have h0:=mul_nonneg aa (sub_nonneg.mpr d0)
    have h2:=mul_nonneg bb (sub_nonneg.mpr d2)
    have h1:=mul_nonneg cc (sub_nonneg.mpr d1)
    have hm:=mul_nonneg (sub_nonneg.mpr ce) (sub_nonneg.mpr d01)
    linarith only [h0,h2,h1,hm]
  have scalar (i : ℤ) : lin H i U*lin L i v≤lin H i u*lin L i V := by
    have M := ord.minors i (i-1) (by omega)
    have h:=pay _ _ _ _ (pos i i) (pos (i-1) (i-1)) (pos (i-1) i) (by linarith only [M] : H (i-1)*L i≤H i*L (i-1))
    unfold lin
    linarith only [h]
  refine ⟨scalar r,?_,scalar _⟩
  have M:=ord.minors (r+1) (r-1) (by omega)
  have h:=pay _ _ _ _ (add_nonneg (pos (r+1) r) (pos r (r+1)))
    (add_nonneg (pos r (r-1)) (pos (r-1) r))
    (add_nonneg (pos r r) (pos (r-1) (r+1)))
    (by linarith only [M] : H r*L r+H (r-1)*L (r+1)≤H (r+1)*L (r-1)+H r*L r)
  simp only [lin,add_sub_cancel_right]
  linarith only [h]

theorem pure_step {d p c n : ℕ} (hd : 2≤d) (hc : c≤d) (hk : 2≤d*p+c)
    (room : n/d+1<d*p+c) :
    let F:=evenCount d hd
    (F (d*p+c) n:ℚ)=lin (sib F p d n) c (rationalState F p (n/d)) ∧
    (F (d*p+c) (n+1):ℚ)=lin (sib F p d n) c (rationalState F p (n/d+1)) := by
  dsimp only
  obtain ⟨l,h⟩ := TP.two_root_scores hd p c n hc hk
  rw [TP.within_zero hd _ _ _ (by omega) room,zero_add] at l
  rw [TP.within_zero hd _ _ _ room room,zero_add] at h
  rw [l,h]
  have castEq (t : ℕ) : (TP.crossCount d hd p c n t:ℚ) =
      lin (sib (evenCount d hd) p d n) c (rationalState (evenCount d hd) p t) := by
    rw [TP.crossCount,←TP.coeff_nat,TP.coeff_cons]
    unfold lin sib TP.coeff TP.fixedRows
    simp only [List.map_map]
    rfl
  exact ⟨castEq _,castEq _⟩

theorem pure_lift {d K p r s y : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hr : r<d) (hk : 2≤d*p+r) (pk : p+1<K) (sy : s≤y) (room : y/d+1<d*p+r)
    (lower : s/d<y/d → exchangeCell (evenCount d (by omega)) p (s/d) (y/d+1)) :
    exchangeCell (evenCount d (by omega)) (d*p+r) s (y+1) := by
  let F:=evenCount d (show 2≤d by omega)
  let j:=d*p+r
  let u:=y/d
  let v:=s/d
  have vu : v≤u := Nat.div_le_div_right sy
  have order := sibling_order hd prior pk sy
  have pair : F p v*F p (u+1)≤F p (v+1)*F p u ∧
      F p v*F (p+1) (u+1)+F (p+1) v*F p (u+1)≤F p (v+1)*F (p+1) u+F (p+1) (v+1)*F p u ∧
      F (p+1) v*F (p+1) (u+1)≤F (p+1) (v+1)*F (p+1) u := by
    rcases lt_or_eq_of_le vu with e|e
    · simpa only [exchangeCell,Nat.add_sub_cancel] using lower e
    · rw [e]; constructor
      · exact le_of_eq (Nat.mul_comm _ _)
      · constructor
        · rw [Nat.mul_comm (F p u),Nat.mul_comm (F (p+1) u),Nat.add_comm]
        · exact le_of_eq (Nat.mul_comm _ _)
  obtain ⟨a,b,c⟩:=pair
  have sep : F p (u+1)*F (p+1) v≤F p u*F (p+1) (v+1) := by
    by_cases empty : v<p
    · rw [show F (p+1) v=0 from evenCount_past _ _ (by omega),Nat.mul_zero]
      omega
    · have z := (evenCount_positive_iff (show 2≤d by omega) p v).2 (by omega)
      have tp:=TP.all_weak hd prior p pk v
      change F (p+1) v*F p (v+1)≤F p v*F (p+1) (v+1) at tp
      apply Nat.le_of_mul_le_mul_left _ z
      calc
        F p v*(F p (u+1)*F (p+1) v) = (F p v*F p (u+1))*F (p+1) v := by ring1
        _ ≤ (F p (v+1)*F p u)*F (p+1) v := Nat.mul_le_mul_right _ a
        _ = F p u*(F (p+1) v*F p (v+1)) := by ring1
        _ ≤ F p u*(F p v*F (p+1) (v+1)) := Nat.mul_le_mul_left _ tp
        _ = _ := by ring1
  let S:=rationalState F p
  have Z:=lift_coeff order (r:ℤ) (S u) (S (u+1)) (S v) (S (v+1))
    (by dsimp [S,rationalState]; exact_mod_cast (by simpa only [Nat.mul_comm] using a))
    (by dsimp [S,rationalState]; exact_mod_cast (by simpa only [Nat.mul_comm] using c))
    (by dsimp [S,rationalState]; exact_mod_cast (by simpa only [Nat.mul_comm,Nat.add_comm] using b))
    (by dsimp [S,rationalState]; exact_mod_cast sep)
  have ls := pure_step (show 2≤d by omega) (p:=p) (n:=s) (c:=r) (by omega) hk (by dsimp [u,v] at vu; omega)
  have hs := pure_step (show 2≤d by omega) (p:=p) (n:=s) (c:=r+1) (by omega) (by omega) (by dsimp [u,v] at vu; omega)
  have ly := pure_step (show 2≤d by omega) (p:=p) (n:=y) (c:=r) (by omega) hk room
  have hy := pure_step (show 2≤d by omega) (p:=p) (n:=y) (c:=r+1) (by omega) (by omega) (by omega)
  simp only [Nat.cast_succ,Nat.add_assoc] at ls hs ly hy
  dsimp only [S,u,v,F] at Z
  rw [←ls.1,←ls.2,←hs.1,←hs.2,←ly.1,←ly.2,←hy.1,←hy.2] at Z
  obtain ⟨l,m,t⟩:=Z
  unfold exchangeCell
  rw [Nat.add_sub_cancel]
  rw [Nat.add_assoc]
  refine ⟨?_,?_,?_⟩
  · norm_cast at l
    simpa only [mul_comm] using l
  · norm_cast at m
    simpa only [mul_comm,add_comm] using m
  · norm_cast at t
    simpa only [mul_comm] using t

end Dary.Carry.Dense
