import Dary.RootTerminalScale
import Dary.RootTerminalCredit
import Dary.RootAmplifiedTransfer
import Dary.RootFreeTransfer
import Dary.CarryDenseTransfer
import Dary.CertCompactGeometry
import Dary.CertNormalizedAll

namespace Dary.Root.Compact
open Profile Carry Scale CertNormalized CertFiniteOrder

private theorem ordered_band {d K j : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (hj : 0<j) (hlt : j+1<K) : OrderedBand (evenCount d (by omega)) j := by
  refine ⟨fun n h=>(evenCount_positive_iff _ _ _).mpr h.le,
    fun n h=>(evenCount_positive_iff _ _ _).mpr h,?_,?_,?_⟩
  · intro u v _ le
    have val := (Dense.scalar_exchanges hd prior hj hlt le).1
    simpa only [Ratio,Nat.mul_comm] using val
  · intro u v _ le
    have val := (Dense.scalar_exchanges hd prior hj hlt le).2
    simpa only [Ratio,Nat.mul_comm] using val
  · intro u v _ le
    exact source_order hd prior hlt u v le

private theorem digit_floor {d : Nat} (hd : 3≤d) (hi : d≤11) :
    1≤digitLo d ∧ 24≤d*digitLo d := by
  rcases (show d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 by omega) with e|e|e|e|e|e|e|e|e <;> subst d <;> decide

/-- The normalized certificate suffices for roots of all depths, including
ternary roots and all intermediate arities. The homogeneous digit may instead
use its global unconditional root step at the same induction stage. -/
theorem normalized_step {d k s y : Nat} (hd : 3≤d) (hi : d≤11) (hk : 3≤k)
    (prior : EarlierColumns d (by omega) k) (hlt : k/d+1<k) (mixed : k%d≠0)
    (width : d*digitLo d≤k/d)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sup : k/d≤s) (gap : s+1≤y)
    (near : (d-1)*(k/d)*(y+1)<(d-1)*(k/d+1)*(s+k/d)+(y+1))
    (ter : d=3 → s≤13*(k/d)) (other : d≠3 → s<24*(k/d)) :
    partitionScore d (by omega) k (s::(y+1)::mid)≤evenCount d (by omega) k (s::(y+1)::mid).sum ∨
    partitionScore d (by omega) k (s::(y+1)::mid)≤partitionScore d (by omega) k ((s+1)::y::mid) := by
  let F:=evenCount d (by omega)
  let p:=k/d
  have ⟨jj,floor24⟩ := digit_floor hd hi
  have prec : k=d*p+k%d := by dsimp [p]; have := Nat.mod_add_div k d; omega
  have dp : d*p<k := by omega
  have jl : digitLo d≤p := (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (digitLo d) (show 1≤d by omega) :
      digitLo d≤d*digitLo d).trans width
  obtain ⟨h,lo,high⟩ := exists_terminal_scale (by omega : 2≤d) jj jl
  let P:=d^h
  let J:=p/P
  let S:=s/P
  let X:=y/P
  have Major : d≤P := by
    cases h with
    | zero => simp only [pow_zero,Nat.div_one] at high; omega
    | succ h => exact (pow_one d) ▸ Nat.pow_le_pow_right (by omega) (show 1≤h+1 by omega)
  have Ppos : 0<P := by omega
  have minJ : 1≤J := jj.trans lo
  have bot : 24≤d*J := floor24.trans (Nat.mul_le_mul_left d lo)
  have jle : J≤p := Nat.div_le_self _ _
  have hs : J≤S := Nat.div_le_div_right sup
  have sx : S≤X := Nat.div_le_div_right (by omega : s≤y)
  have ss : P*S≤s := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self s P
  have jp : J*P≤p := Nat.div_mul_le_self p P
  have sn : s<(S+1)*P := by
    have r:=Nat.mod_lt s Ppos
    have e:=Nat.mod_add_div s P
    dsimp only [S]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ P]; omega
  have ceil : ceilQ P (y+1)=X+1 := by simpa only [Nat.add_one_sub_one] using ceil_eq_previous Ppos (Nat.zero_lt_succ y)
  have xp : y+1≤P*(X+1) := (ceilQ_le_iff Ppos).mp ceil.le
  have xh := compact_top (P:=P) hd Major minJ (Nat.zero_lt_succ y) near
  simp only [Nat.add_one_sub_one] at xh
  have row := compact_rows (d:=d) Ppos ter other
  have cert := all_corners hd hi lo high hs row sx xh
  have choice := choice_of_corner (by omega : 2≤d) sx (ordered_band hd prior minJ (by omega)) cert
  change terminalChoice F d J S X at choice
  rcases choice with dense|⟨support,growth|pay⟩
  · right
    have w : (if d=3 then 5 else max d 6)=Dense.weight d := by simp [Dense.weight,Nat.max_comm]
    have diff : 2*(X+1)≤Dense.weight d*J := by dsimp only [denseCut] at dense; rw [w] at dense; omega
    have pwt := Nat.mul_le_mul_left (Dense.weight d) jp
    have m := Nat.mul_le_mul_right P diff
    have thick : 2*(y+1)≤Dense.weight d*p := by nlinarith only [pwt,m,xp]
    have wbd : Dense.weight d≤2*d := by
      unfold Dense.weight
      split <;> omega
    have small := Nat.mul_le_mul_right p wbd
    apply Dense.transfer hd prior hlt (by omega) (Dense.capacity_iff.mpr (by change 2*(y+1)≤Dense.weight d*(p+1)+1; nlinarith only [thick,Nat.zero_le (Dense.weight d)])) _ mid
    nlinarith only [thick,small,dp]
  · exact normalized_growth hd hi prior hlt mid len (fun a ha=>(range a ha).1)
      gap Major bot support growth
  · have spread := terminal_spread hd hi prior hlt (by omega : s≤y+1) bot support
    dsimp only at spread
    change widthRatio F p (y+1) ≤ ((num F J S (ceilQ P (y+1)):ℚ)/(den F J S (ceilQ P (y+1)):ℚ))*widthRatio F p s at spread
    rw [ceil] at spread
    let u:=num F J S (X+1)
    let v:=den F J S (X+1)
    let rho:=(u:ℚ)/(v:ℚ)
    have vpos : 0<v := by
      have jx := (evenCount_positive_iff (by omega : 2≤d) J (X+1)).mpr (by omega)
      have js := (evenCount_positive_iff (by omega : 2≤d) (J+1) S).mpr support
      exact Nat.mul_pos (Nat.mul_pos (by decide) jx) js
    have ps : p<s := lt_of_not_ge (fun bad=> (Nat.not_le_of_lt support) (show S≤J from Nat.div_le_div_right bad))
    have hp : 0<p := lt_of_lt_of_le minJ jle
    change (X+1≤d*J ∧ 0<v ∧ u≤2*v) ∨
      (2*(X+1)≤d*S ∧ u<2*v ∧ 24*v*(S+1)^3≤credit (exponent d S (X+1)) J (S+1)*(2*v-u)) at pay
    right
    rcases pay with cheap|⟨geom,rho_lt,amount⟩
    · have xdp : y+1≤d*p := by
        have z:=Nat.mul_le_mul_left P cheap.1
        have r:=Nat.mul_le_mul_left d jp
        nlinarith only [xp,z,r]
      have r2 : rho≤2 := (div_le_iff₀ (show (0:ℚ)<v by exact_mod_cast vpos)).mpr (by exact_mod_cast cheap.2.2)
      apply Telescope.free_transfer hd prior mid len range (by omega) hp hlt ps _ (by omega)
      exact spread.trans (mul_le_mul_of_nonneg_right r2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    · have r2 : rho≤2 := (div_le_iff₀ (show (0:ℚ)<v by exact_mod_cast vpos)).mpr (by exact_mod_cast rho_lt.le)
      have room (t) (st : s≤t) (ty : t<y) := TermCredit.terminal_room hd Major ss xp jp sn geom (by omega : t+2≤y+1)
      apply Telescope.amplified_transfer hd prior mid len range (by omega) hp hlt ps rho r2 spread
        (exponent d S (X+1)) _ (fun t st ty=> (room t st ty).1) (fun t st ty=> (room t st ty).2.1)
      have z : J*s≤p*(S+1) := by
        have a:=Nat.mul_le_mul_left J sn.le
        have b:=Nat.mul_le_mul_right (S+1) jp
        nlinarith only [a,b]
      exact TermCredit.certified_power (Nat.zero_lt_succ S) (by omega : 0<s) z vpos rho_lt amount

end Dary.Root.Compact
