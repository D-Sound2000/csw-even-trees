import Dary.CertEnvelope
import Dary.CertLow

namespace Dary.CertLow
open Dary.CertNormalized (Ratio)

structure Order (F : Nat → Nat → Nat) (p : Nat) : Prop where
  low_pos : ∀ n, p ≤ n → 0 < F p n
  high_pos : ∀ n, p < n → 0 < F (p+1) n
  low_mono : Monotone (F p)
  high_mono : Monotone (F (p+1))
  low_growth : ∀ u v, p ≤ u → u ≤ v → Ratio (F p (v+1)) (F p v) (F p (u+1)) (F p u)
  high_growth : ∀ u v, p < u → u ≤ v →
    Ratio (F (p+1) (v+1)) (F (p+1) v) (F (p+1) (u+1)) (F (p+1) u)
  widths : ∀ u v, u ≤ v → Ratio (F (p+1) u) (F p u) (F (p+1) v) (F p v)

private theorem rmul {a b c d x y z w : Nat} (u : Ratio a b c d) (v : Ratio x y z w) :
    Ratio (a*x) (b*y) (c*z) (d*w) := by
  simpa only [Ratio, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul u v

private theorem rtrans {a b c d e f : Nat} (u : Ratio a b c d) (v : Ratio c d e f)
    (hd : 0 < d) : Ratio a b e f := by
  unfold Ratio at *
  apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
  calc
    d*(a*f) = f*(a*d) := by ring1
    _ ≤ f*(c*b) := Nat.mul_le_mul_left _ u
    _ = b*(c*f) := by ring1
    _ ≤ b*(e*d) := Nat.mul_le_mul_left _ v
    _ = d*(e*b) := by ring1

theorem growth_at {F : Nat → Nat → Nat} {d p l h a s x : Nat}
    (order : Order F p) (hd : 4 ≤ d) (hp : 0 < p) (pl : p ≤ l)
    (ls : l ≤ s) (sh : s ≤ h) (la : l+2 ≤ a) (ax : a ≤ x)
    (g : growth F d p l h a) : growth F d p s s x := by
  let y := (d-1)*l
  let z := (d-1)*s
  have yz : y ≤ z := Nat.mul_le_mul_left _ ls
  have yPos : 0 < y := Nat.mul_pos (by omega) (by omega)
  have ry : Ratio (z+1) z (y+1) y := by
    unfold Ratio
    simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_comm z y] using Nat.add_le_add_left yz (y*z)
  have ra : a-1+1=a := by omega
  have rx : x-1+1=x := by omega
  have gr := order.high_growth (a-1) (x-1) (by omega) (by omega)
  rw [ra,rx] at gr
  have givenRatio : Ratio ((y+1)*F (p+1) a) (y*F (p+1) (a-1)) (F p (h+1)) (F p h) := by
    simpa only [growth,growthValues,Ratio,y,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using g
  have t := rtrans (rmul ry gr) givenRatio (Nat.mul_pos yPos (order.high_pos _ (by omega)))
  have result := rtrans t (order.low_growth s h (by omega) sh) (order.low_pos _ (by omega))
  simpa only [growth,growthValues,Ratio,z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using result

/-- A larger static profile and a smaller ratio spread both improve the signed
budget. This implication also covers zero cost payment. -/
private theorem pay_mono {u c v a b A B cost cost' static static' : Nat}
    (spread : b*A ≤ B*a) (ap : 0<a) (Ap : 0<A) (vp : 0<v)
    (guard : u*B ≤ c*A) (payment : v*A*cost ≤ (c*A-u*B)*static)
    (lmono : cost' ≤ cost) (smono : static ≤ static') :
    u*b ≤ c*a ∧ v*a*cost' ≤ (c*a-u*b)*static' := by
  have sb : u*(b*A) ≤ u*(B*a) := Nat.mul_le_mul_left _ spread
  have gc := Nat.mul_le_mul_right a guard
  have upper : (u*b)*A ≤ (c*a)*A := by
    calc
      _ = u*(b*A) := by ring1
      _ ≤ u*(B*a) := sb
      _ = (u*B)*a := by ring1
      _ ≤ (c*A)*a := gc
      _ = _ := by ring1
  have nb : u*b ≤ c*a := Nat.le_of_mul_le_mul_right upper Ap
  have oldSum := congrArg (fun n : Nat => n*a) (Nat.sub_add_cancel guard)
  have newSum := congrArg (fun n : Nat => n*A) (Nat.sub_add_cancel nb)
  dsimp only at oldSum newSum
  rw [Nat.add_mul] at oldSum newSum
  have gap : (c*A-u*B)*a ≤ (c*a-u*b)*A := by
    have agg : c*a*A=c*A*a := by ring1
    have delta : (u*b)*A ≤ (u*B)*a := by simpa only [Nat.mul_assoc] using sb
    omega
  refine ⟨nb,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=A) _ Ap
  calc
    A*(v*a*cost') = a*(v*A*cost') := by ring1
    _ ≤ a*(v*A*cost) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lmono)
    _ ≤ a*((c*A-u*B)*static) := Nat.mul_le_mul_left _ payment
    _ = ((c*A-u*B)*a)*static := by ring1
    _ ≤ ((c*a-u*b)*A)*static' := Nat.mul_le_mul gap smono
    _ = A*((c*a-u*b)*static') := by ring1

theorem signed_at {F : Nat → Nat → Nat} {d p l B s x : Nat} (order : Order F p)
    (hd : 4 ≤ d) (pl : p ≤ l) (ls : l ≤ s) (sx : s+2 ≤ x) (xB : x ≤ B)
    (proof : signed F d p l B) : signed F d p s x := by
  rcases proof with ⟨gL,guard,free | zero | pay⟩
  all_goals
    have gS : 0 < F (p+1) s := lt_of_lt_of_le gL (order.high_mono ls)
    let u := d/2
    let v := d-1-u
    let c := u+v
    let a := F (p+1) s*F p x
    let b := F (p+1) x*F p s
    let A := F (p+1) l*F p B
    let C := F (p+1) B*F p l
    have ra := order.widths x B xB
    have rs : Ratio (F p s) (F (p+1) s) (F p l) (F (p+1) l) := by
      simpa only [Ratio,Nat.mul_comm] using order.widths l s ls
    have spread : b*A ≤ C*a := by
      simpa only [Ratio,b,A,C,a,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using rmul ra rs
    have ap : 0<a := Nat.mul_pos gS (order.low_pos _ (by omega))
    have Ap : 0<A := Nat.mul_pos gL (order.low_pos _ (by omega))
    have vp : 0<v := by dsimp [v,u]; omega
    have gu : u*C ≤ c*A := by simpa only [u,v,c,C,A,Nat.mul_assoc] using guard
    let xCap := (x+d-1)/d
    let bCap := (B+d-1)/d
    have cap : xCap ≤ bCap := Nat.div_le_div_right (by omega)
    have nonnegative := (pay_mono (cost:=0) (cost':=0) (static:=0) (static':=0)
      spread ap Ap vp gu (by simp) (by rfl) (by rfl)).1
    refine ⟨gS, ?_, ?_⟩
    · simpa only [a,b,c,u,v,Nat.mul_assoc] using nonnegative
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (Nat.eq_zero_of_le_zero (le_trans (order.low_mono cap) (Nat.le_of_eq zero))))
  · right; right
    let q := d-2
    have LM := Nat.mul_le_mul (Nat.pow_le_pow_left (order.low_mono cap) q)
      (order.high_mono (show x-2 ≤ B-2 by omega))
    have SM := Nat.mul_le_mul (Nat.pow_le_pow_left (order.low_mono ls) q) (order.high_mono ls)
    have given : v*A*(F p bCap^q * F (p+1) (B-2)) ≤
        (c*A-u*C)*(F p l^q * F (p+1) l) := by
      simpa only [v,A,u,C,c,bCap,q,Nat.mul_assoc] using pay
    have res := (pay_mono spread ap Ap vp gu given LM SM).2
    simpa only [u,v,c,a,b,xCap,q,Nat.mul_assoc] using res

theorem pointwise_of_corner {F : Nat → Nat → Nat} {d p s x : Nat} (hd : 4 ≤ d)
    (hp : 0 < p) (sx : s+2 ≤ x) (order : Order F p) (h : corner F d p s x) :
    x ≤ dense d p ∨ growth F d p s s x ∨ signed F d p s x ∨ allPatch F d p s x := by
  rcases h with dense | ⟨l,h,a,pl,ls,sh,la,ax,g⟩ | ⟨l,B,pl,ls,xB,signed⟩ | patch
  · exact Or.inl dense
  · exact Or.inr (Or.inl (growth_at order hd hp pl ls sh la ax g))
  · exact Or.inr (Or.inr (Or.inl (signed_at order hd pl ls sx xB signed)))
  · exact Or.inr (Or.inr (Or.inr patch))

end Dary.CertLow
