import Dary.CarryStatic
import Dary.CarrySupport
import Dary.CarryNonstarLocal
import Dary.RootFactorial

namespace Dary.Carry
open Dary.Profile

theorem childDet_row {d : ℕ} (hd : 2≤d) (p q : ℕ) :
    childDet (countWindow d hd p q) (countWindow d hd (p+1) q) =
      fun k => detCoeff k (rowWindow d hd p q) := by
  funext k
  cases k <;> simp only [childDet,detCoeff,conv,pairs,rowWindow,Bool.false_eq_true,if_false,if_true,
    Window.det,polarDet] <;> ring1

theorem local_old {d j q : ℕ} (hd : 2≤d) (hj : 0<j) (h : LocalRegular d hd j q)
    {v : ℕ} (hv : v≤d) :
    (countWindow d hd (d*j+v) q).second ≤ weightedQuad
      (fun r => crossing (d-2) r (evenCount d hd j q) (evenCount d hd (j+1) q))
      v (fun k => detCoeff k (rowWindow d hd j q)) := by
  exact (h.2 _ hv).trans (weightedQuad_weights_mono (static_dominated hd hj) _ _ h.1)

/-- Nonstar carry step. The two local induction inputs concern a smaller
column and a smaller host, and the cloning/deletion inputs come only from
strictly earlier source targets. -/
theorem local_nonstar_center {d K : ℕ} (hd₄ : 4≤d) (hd : 2≤d)
    (prior : Root.EarlierColumns d hd K) (p c n : ℕ) (hp : 1≤p) (hc : c<d)
    (hK : d*p+c+1<K) (child : LocalRegular d hd p (n+1))
    (old : LocalRegular d hd (d*p+c) (n+1)) :
    LocalRegular d hd (d*p+c) (d*(n+1)) := by
  let q := n+1
  let j := d*p+c
  let C := evenCount d hd
  let width := fun i : Bool => if i then j+1 else j
  let digit := fun i : Bool => if i then c+1 else c
  let a := rowWindow d hd j q
  let f := countWindow d hd p q
  let g := countWindow d hd (p+1) q
  let xs := (staticCap d q).map (rationalState C p)
  have dp : d≤d*p := by simpa using Nat.mul_le_mul_left d hp
  have pd : 2*p≤d*p := Nat.mul_le_mul_right p hd
  have we i : width i=d*p+digit i := by cases i <;> simp [width,digit,j,Nat.add_assoc]
  have lower i : 2≤width i := by rw [we]; omega
  have small i : width i<K := by cases i <;> dsimp [width,j] <;> omega
  have dig i : digit i≤d := by cases i <;> dsimp [digit] <;> omega
  have hk : 0<j := by dsimp [j]; omega
  have eq (i : Bool) : rowWindow d hd j (d*q) i =
      carryWindow d (a i) (profWindow d (digit i) f g) := by
    have h := countWindow_carry hd p (digit i) n (dig i) (by rw [←we]; exact lower i)
    rw [←we] at h
    exact h
  have supp (i : Bool) (h : 0<(a i).now) :
      (width i:ℚ)≤q ∧ 0<f.now ∧ 0<g.now := by
    have hh : 0 < C (width i) q := by exact_mod_cast (show (0:ℚ)<C (width i) q from h)
    have wh := (evenCount_positive_iff hd _ _).1 hh
    have hdp : d*p≤width i := by rw [we]; omega
    exact ⟨by exact_mod_cast wh,by
      change (0:ℚ)<C p q; exact_mod_cast (evenCount_positive_iff hd p q).2 (by omega),by
      change (0:ℚ)<C (p+1) q; exact_mod_cast (evenCount_positive_iff hd (p+1) q).2 (by omega)⟩
  have fact (i : Bool) : (d.factorial:ℚ)*(a i).now ≤ crossing d (digit i) f.now g.now := by
    have h := Root.Factorial.factorial_profile hd hp (dig i) q
    rw [←we] at h
    change (d.factorial:ℚ)*C (width i) q ≤ d.choose (digit i)*
      (C p q:ℚ)^(d-digit i)*(C (p+1) q:ℚ)^(digit i)
    exact_mod_cast h
  have lowI (i : Bool) : (a i).second ≤ weightedQuad (rationalMarks xs) (digit i) (childDet f g) := by
    rw [childDet_row]
    have h := child.2 _ (dig i)
    rw [←we] at h
    exact h
  have keys : ∀ v, v≤d →
      (∀ k, 0≤detCoeff k (rowWindow d hd j (d*q))) ∧
      (countWindow d hd (d*j+v) q).second +
        oneSlot (d-2+1) v (a false).now (a true).now (a false).second (a true).second ≤
       weightedQuad (fun r=>crossing (d-2) r (a false).now (a true).now)
        v (fun k=>detCoeff k (rowWindow d hd j (d*q))) := by
    intro v hv
    rw [funext eq]
    apply propagate_profiles (fun i => (width i:ℚ)) digit a f g hd₄ dig
      (fun i l => by cases i <;> cases l <;> dsimp [digit] <;> omega)
      (by exact_mod_cast hp)
      (fun i => by dsimp only; rw [we i]; exact_mod_cast Nat.le_add_right (d*p) (digit i))
      (fun i l => by dsimp only; rw [we i]; exact_mod_cast (show d*p+digit l ≤ d*p+digit i+1 by
        cases i <;> cases l <;> dsimp [digit] <;> omega))
      (fun i => source_growth hd prior (by have := lower i; omega) (small i) q)
      (source_growth hd prior hp (by omega) q) _ _ (fun i=>countWindow_second_nonneg hd (width i) q)
      supp fact xs (by simp [xs,static_length hd]) (static_nonnegative hd)
      (static_weight_room hd hp) lowI v _ (local_old hd hk old hv)
    · simpa only [Nat.cast_succ] using source_growth hd prior (show 0<p+1 by omega) (by omega) q
    · rw [childDet_row]; exact child.1
  constructor
  · exact (keys 0 (by omega)).1
  · intro v hv
    have s := (keys v hv).2
    change (countWindow d hd (d*j+v) (d*q)).second ≤
      weightedQuad (rationalMarks ((staticCap d (d*q)).map (rationalState C j))) v _
    rw [staticCap_digits (by omega),List.map_replicate]
    simp only [rationalState]
    rw [show rationalMarks (List.replicate (d-2) ((C j q:ℚ),(C (j+1) q:ℚ))) =
      (fun r => crossing (d-2) r (C j q) (C (j+1) q)) from funext (fun r => rationalMarks_replicate _ _ _ _)]
    rw [countWindow_second_carry hd j v n hv (by have h := Nat.mul_le_mul_left d hk; omega)]
    simpa only [show d-2+1=d-1 by omega] using s

end Dary.Carry
