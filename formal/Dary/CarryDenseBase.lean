import Dary.CarryDenseBaseRows

namespace Dary.Carry.Dense
open Profile

/-- Mixed coefficient after an inward move, on each side of the star transition. -/
def sector (a b : Bool) (s x d : ℚ) :=
  let g (hi : Bool) (n : ℚ) := tripleCount n (if hi then n-d else 0)
  pairCount (s+1)*g b (x-1)+g a (s+1)*pairCount (x-1) -
    (pairCount s*g b x+g a s*pairCount x)

set_option maxHeartbeats 3000000 in
private theorem both_low (s x d : ℚ) (hs : 2≤s) (hx : s+2≤x) : 0≤sector false false s x d := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hx
  dsimp [sector,pairCount,tripleCount]
  exact (show 0≤(2+v*((11/3)+v*(2+v*((1/3))))+u*((11/3)+v*((11/2)+v*(2+v*((1/6))))+u*(2+v*((5/2)+v*((1/2)))+u*((1/3)+v*((1/3))))) : ℚ) by positivity).trans_eq (by ring1)

set_option maxHeartbeats 3000000 in
private theorem both_high (s x d : ℚ) (ds : d≤s) (sx : s+2≤x) (cap : 2*x≤3*d+1) :
    0≤sector true true s x d := by
  let u:=s-d
  let v:=x-s-2
  let w:=3*d+1-2*x
  have hu : 0≤u := sub_nonneg.mpr ds
  have hv : 0≤v := by dsimp [v]; linarith
  have hw : 0≤w := sub_nonneg.mpr cap
  have hD : d=2*u+2*v+3+w := by dsimp [u,v,w]; ring1
  have hS : s=3*u+2*v+3+w := by dsimp [u,v,w]; ring1
  have hX : x=3*u+3*v+5+w := by dsimp [u,v,w]; ring1
  rw [hD,hS,hX]
  dsimp [sector,pairCount,tripleCount]
  exact (show 0≤(2+w*((11/3)+w*(2+w*((1/3))))+v*((28/3)+w*(13+w*((9/2)+w*((1/3))))+v*((37/2)+w*((31/2)+w*((5/2)))+v*((97/6)+w*((37/6))+v*(5))))+u*(6+w*(11+w*(3))+v*((63/2)+w*(26+w*(3))+v*(44+w*(15)+v*((37/2))))+u*(15+w*(9)+v*((75/2)+w*(9)+v*((45/2)))+u*(9+v*(9)))) : ℚ) by positivity).trans_eq (by ring1)

set_option maxHeartbeats 3000000 in
private theorem middle (s x d : ℚ) (hs : 2≤s) (ds : s+1≤d) (xd : d+1≤x)
    (step : x=d+1 ∨ d+2≤x) (cap : 2*x≤3*d+1) : 0≤sector false true s x d := by
  obtain h|h:=step
  · let u:=s-2
    let v:=d-s-1
    have hu : 0≤u := sub_nonneg.mpr hs
    have hv : 0≤v := by dsimp [v]; linarith
    have hS : s=2+u := by dsimp [u]; ring1
    have hD : d=3+u+v := by dsimp [u,v]; ring1
    rw [h,hS,hD]
    dsimp [sector,pairCount,tripleCount]
    exact (show 0≤(4+v*((14/3)+v*(2+v*((1/3))))+u*((23/3)+v*(7+v*(2+v*((1/6))))+u*((9/2)+v*(3+v*((1/2)))+u*((5/6)+v*((1/3))))) : ℚ) by positivity).trans_eq (by ring1)
  · by_cases split : 2*(x-d-1)≤s
    · let v:=x-d-2
      let w:=s-2*(x-d-1)
      let u:=d-s-1
      have hu : 0≤u := by dsimp [u]; linarith
      have hv : 0≤v := by dsimp [v]; linarith
      have hw : 0≤w := sub_nonneg.mpr split
      have hS : s=2+2*v+w := by dsimp [v,w]; ring1
      have hD : d=3+2*v+w+u := by dsimp [u,v,w]; ring1
      have hX : x=5+3*v+w+u := by dsimp [u,v,w]; ring1
      rw [hS,hD,hX]
      dsimp [sector,pairCount,tripleCount]
      exact (show 0≤(8+w*((43/3)+w*((15/2)+w*((7/6))))+v*((100/3)+w*(38+w*((21/2)+w*((1/3))))+v*(47+w*((59/2)+w*((5/2)))+v*((80/3)+w*((37/6))+v*(5))))+u*((23/3)+w*((21/2)+w*(4+w*((1/3))))+v*(25+w*(20+w*(3))+v*(25+w*((17/2))+v*((23/3))))+u*(3+w*((5/2)+w*((1/2)))+v*(6+w*((5/2))+v*(3))+u*((1/3)+w*((1/6))+v*((1/3))))) : ℚ) by positivity).trans_eq (by ring1)
    · let u:=s-2
      let w:=2*(x-d-1)-s
      let v:=3*d+1-2*x
      have hu : 0≤u := sub_nonneg.mpr hs
      have hv : 0≤v := sub_nonneg.mpr cap
      have hw : 0≤w := by dsimp [w]; linarith
      have hS : s=2+u := by dsimp [u]; ring1
      have hD : d=3+u+w+v := by dsimp [u,v,w]; ring1
      have hX : x=5+3*u/2+3*w/2+v := by dsimp [u,v,w]; ring1
      rw [hS,hD,hX]
      dsimp [sector,pairCount,tripleCount]
      exact (show 0≤(8+w*(10+w*((21/4)+w*((9/8))))+v*((23/3)+w*(8+w*((9/4)))+v*(3+w*((3/2))+v*((1/3))))+u*((50/3)+w*(17+w*(6+w*((9/16))))+v*((25/2)+w*((17/2)+w*((9/8)))+v*(3+w*((3/4))+v*((1/6))))+u*((47/4)+w*((71/8)+w*((27/16)))+v*((25/4)+w*((9/4))+v*((3/4)))+u*((10/3)+w*((23/16))+v*((23/24))+u*((5/16))))) : ℚ) by positivity).trans_eq (by ring1)

theorem exchange_two {d K s x : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hK : 3<K) (sep : s+2≤x) (cap : 2*x≤3*d+1) :
    exchangeCell (evenCount d (by omega)) 2 s x := by
  let F:=evenCount d (show 2≤d by omega)
  obtain ⟨low,high⟩:=scalar_exchanges (j:=2) (y:=x-1) hd prior (by decide) hK (by omega : s≤x-1)
  rw [show x-1+1=x by omega] at low high
  refine ⟨low,?_,high⟩
  change F 2 s*F 3 x+F 3 s*F 2 x≤F 2 (s+1)*F 3 (x-1)+F 3 (s+1)*F 2 (x-1)
  by_cases small : s<2
  · rw [show F 2 s=0 from evenCount_past _ _ small,show F 3 s=0 from evenCount_past _ _ (by omega)]
    simp
  have xpred : ((x-1:ℕ):ℚ)=(x:ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have tagged (n : ℕ) (b : Bool) (tag : if b then d≤n else n≤d) (bound : n≤2*d) :
      (F 3 n:ℚ)=tripleCount n (if b then (n:ℚ)-d else 0) := by
    cases b
    · exact triple_low hd _ tag
    · exact triple_high hd _ tag bound
  have bridge (a b : Bool) (ls : if a then d≤s else s+1≤d) (hx : if b then d≤x-1 else x≤d)
      (pay : 0≤sector a b s x d) :
      (F 2 s:ℚ)*F 3 x+F 3 s*F 2 x≤F 2 (s+1)*F 3 (x-1)+F 3 (s+1)*F 2 (x-1) := by
    change ((evenCount d _ 2 s:ℕ):ℚ)*_+_*_≤_*_+_*_
    simp only [F,pair_eq]
    rw [tagged s a (by cases a <;> simp_all <;> omega) (by omega),tagged (s+1) a (by cases a <;> simp_all <;> omega) (by omega),
      tagged x b (by cases b <;> simp_all <;> omega) (by omega),tagged (x-1) b (by cases b <;> simp_all <;> omega) (by omega)]
    simp only [xpred,Nat.cast_add,Nat.cast_one]
    exact sub_nonneg.mp pay
  by_cases lo : x≤d
  · exact_mod_cast bridge false false (by simpa using (show s+1≤d by omega)) lo
      (both_low _ _ _ (by exact_mod_cast (show 2≤s by omega)) (by exact_mod_cast sep))
  by_cases hi : d≤s
  · exact_mod_cast bridge true true hi (by simpa using (show d≤x-1 by omega)) (both_high _ _ _ (by exact_mod_cast hi)
      (by exact_mod_cast sep) (by exact_mod_cast cap))
  have step : x=d+1 ∨ d+2≤x := by omega
  exact_mod_cast bridge false true (by simpa using (show s+1≤d by omega)) (by simpa using (show d≤x-1 by omega))
    (middle _ _ _ (by exact_mod_cast (show 2≤s by omega)) (by exact_mod_cast (show s+1≤d by omega))
      (by exact_mod_cast (show d+1≤x by omega)) (by exact_mod_cast step) (by exact_mod_cast cap))

end Dary.Carry.Dense
