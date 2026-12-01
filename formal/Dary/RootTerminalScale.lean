import Dary.RootRelative
import Dary.CertOuterRoot
import Dary.CertEnvelope

namespace Dary.Root.Scale
open Profile CertNormalized

/-- At a rounded normalized cell, the certificate's numerator and denominator
bound the width spread between the original pair of movers. -/
theorem terminal_spread {d K p s x h : Nat} (hd : 3≤d) (hi : d≤11)
    (prior : EarlierColumns d (by omega) K) (hlt : p+1<K) (sx : s≤x)
    (bottom : 24≤d*(p/d^h)) (sup : p/d^h<s/d^h) :
    let F:=evenCount d (by omega)
    let J:=p/d^h
    let S:=s/d^h
    let X:=ceilQ (d^h) x
    widthRatio F p x≤((num F J S X:ℚ)/(den F J S X:ℚ))*widthRatio F p s := by
  let F:=evenCount d (by omega)
  let J:=p/d^h
  let S:=s/d^h
  let X:=ceilQ (d^h) x
  change 24≤d*J at bottom
  have jj : 0<J := by
    by_cases zero : J=0
    · rw [zero,Nat.mul_zero] at bottom; omega
    · exact Nat.pos_of_ne_zero zero
  have tern (e : d=3) : 2≤J := by
    have eq := congrArg (fun a=>a*J) e
    change d*J=3*J at eq
    omega
  have sx' : S≤X := (Nat.div_le_div_right sx).trans (Nat.le_add_right _ _)
  have pos (i n : Nat) (le : i≤n) : 0<(F i n:ℚ) := by
    dsimp only [F]
    exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) i n).mpr le
  have L := width_bounds hd prior h p s hlt jj tern sup
  have R := width_bounds hd prior h p x hlt jj tern (sup.trans_le (Nat.div_le_div_right sx))
  let rho:=(num F J S X:ℚ)/(den F J S X:ℚ)
  have pay : (1000001/1000000:ℚ)*widthRatio F J X ≤ rho*widthRatio F J S := by
    have a:=pos J S (by exact sup.le)
    have b:=pos (J+1) S (by exact sup)
    have c:=pos J X (le_trans sup.le sx')
    dsimp only [rho,num,den,widthRatio]
    push_cast
    apply le_of_eq
    field_simp [a.ne',b.ne',c.ne']
    <;> ring1
  exact cancel_width_budget (vpos:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (zero_le_one.trans (perturb_one_le d h p)) (digitProduct_pos (by omega) h p).le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    R.2 L.1 (compact_error hd hi bottom rfl) pay

/-- The growth test imposes one scalar comparison on the terminal cell.
Its relative gain is enough to cover losses for all actual middle capacities. -/
theorem normalized_growth {d k s y h : Nat} (hd : 3≤d) (hi : d≤11)
    (prior : EarlierColumns d (by omega) k) (hlt : k/d+1<k)
    (mid : List Nat) (len : mid.length+2=d) (mins : ∀u∈mid,s≤u)
    (gap : s+1≤y) (major : d≤d^h) (bottom : 24≤d*(k/d/d^h)) (sup : k/d/d^h<s/d^h)
    (test : CertNormalized.growth (evenCount d (by omega)) d (k/d/d^h) (s/d^h) (s/d^h) (y/d^h)) :
    partitionScore d (by omega) k (s::(y+1)::mid)≤evenCount d (by omega) k (s::(y+1)::mid).sum ∨
    partitionScore d (by omega) k (s::(y+1)::mid)≤partitionScore d (by omega) k ((s+1)::y::mid) := by
  let F:=evenCount d (by omega)
  let p:=k/d
  let j:=p/d^h
  let S:=s/d^h
  let X:=y/d^h
  let q:=(d-1)*d*S
  let E:=perturb d h p
  have sx : S≤X := Nat.div_le_div_right (by omega : s≤y)
  change 24≤d*j at bottom
  have jj : 0<j := by
    by_cases zero : j=0
    · rw [zero,Nat.mul_zero] at bottom; omega
    · exact Nat.pos_of_ne_zero zero
  have tern (e : d=3) : 2≤j := by
    have eq := congrArg (fun a=>a*j) e
    change d*j=3*j at eq
    omega
  have L := (growth_bounds hd prior h p s hlt jj tern sup p (Or.inl rfl)).1
  have R := (growth_bounds hd prior h p y hlt jj tern (sup.trans_le sx) (p+1) (Or.inr rfl)).2
  have sp : p<s := by
    by_contra hbad
    have bad : s≤p := Nat.le_of_not_gt hbad
    have contra : s/d^h≤p/d^h := Nat.div_le_div_right bad
    exact (Nat.not_lt_of_ge contra) sup
  have pos (i n : Nat) (le : i≤n) : 0<(F i n:ℚ) := by
    dsimp only [F]; exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) i n).mpr le
  have pv := pos j S sup.le
  have px := pos (j+1) X (sup.trans_le sx)
  have raw : (1000001:ℚ)*((q:ℚ)+1)*F j S*F (j+1) (X+1)≤
      1000000*q*F j (S+1)*F (j+1) X := by
    dsimp only [CertNormalized.growth] at test
    dsimp only [q,F,j,p,S,X]
    exact_mod_cast test
  have margin : (1000001/1000000:ℚ)*((q:ℚ)+1)*growth F (j+1) X ≤ (q:ℚ)*growth F j S := by
    rw [growth,growth,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ px pv]
    linarith only [raw]
  have epos : 0≤E := zero_le_one.trans (perturb_one_le d h p)
  have budget := compact_error hd hi bottom (show p/d^h=j from rfl)
  have qpositive : (0:ℚ)≤q+1 := by positivity
  have high : 0≤growth F (j+1) X := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left R qpositive
  have h2 := mul_le_mul_of_nonneg_left h1 epos
  have h3 := mul_le_mul_of_nonneg_right budget (mul_nonneg qpositive high)
  have h4 := mul_le_mul_of_nonneg_left L (Nat.cast_nonneg q)
  change growth F j S≤E*growth F p s at L
  change (E:ℚ)^2*(((q:ℚ)+1)*growth F (j+1) X) ≤ _ at h3
  have H : ((q:ℚ)+1)*growth F (p+1) y≤(q:ℚ)*growth F p s := by
    apply le_of_mul_le_mul_left (a:=E) _ (zero_lt_one.trans_le (perturb_one_le d h p))
    change E*(((q:ℚ)+1)*growth F (p+1) y)≤E*((q:ℚ)*growth F p s)
    change E*(((q:ℚ)+1)*growth F (p+1) y)≤E*(((q:ℚ)+1)*(E*growth F (j+1) X)) at h2
    change (q:ℚ)*growth F j S≤(q:ℚ)*(E*growth F p s) at h4
    linarith only [h2,h3,margin,h4]
  have qs : q≤s+mid.sum := by
    have b := Nat.div_mul_le_self s (d^h)
    have cb := Nat.mul_le_mul_right S major
    have ss : d*S≤s := by change S*d^h≤s at b; nlinarith only [cb,b]
    have scaled := Nat.mul_le_mul_left (d-1) ss
    exact (by dsimp [q]; rwa [Nat.mul_assoc] : q≤(d-1)*s).trans (outer_mass mid mins len)
  have two : 2≤k := le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (k/d)))) hlt
  apply relative_growth hd two prior hlt mid qs sp.le gap
  rw [growth,growth,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (pos (p+1) y (by omega)) (pos p s sp.le)] at H
  have exact' : ((q:ℚ)+1)*F p s*F (p+1) (y+1)≤(q:ℚ)*F p (s+1)*F (p+1) y := by linarith only [H]
  exact_mod_cast exact'

end Dary.Root.Scale
