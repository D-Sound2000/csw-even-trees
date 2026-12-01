import Dary.CertLeadingDigits
import Dary.RootScale

namespace Dary.CertStarTilt
open Profile Root.Scale

private theorem under_floor {d p s x : Nat} (hd : 12≤d) (hp : 3≤p)
    (near : (d-1)*p*x < (d-1)*(p+1)*(s+p)+x)
    (dense : d*(p+1)≤2*x) : (d-2)*p≤2*s+1 := by
  let A:=d-1
  let T:=A*p-1
  have a0 : 11≤A := by dsimp [A]; omega
  have un : T+1=A*p := by
    have : 0<A*p := Nat.mul_pos (by omega) (by omega)
    dsimp [T]; omega
  change A*p*x < A*(p+1)*(s+p)+x at near
  rw [←un,Nat.add_mul,Nat.one_mul] at near
  have h1 := Nat.mul_le_mul_right T dense
  have h2 := Nat.mul_lt_mul_of_pos_left (show T*x < A*(p+1)*(s+p) by omega) (by decide : 0<2)
  have h3 : (p+1)*(d*T)<(p+1)*(2*A*(s+p)) := by nlinarith only [h1,h2]
  have h4 := Nat.lt_of_mul_lt_mul_left h3
  have h5 := congrArg (fun n : Nat=>d*n) un
  have de : d-2+2=d := by omega
  by_contra! z
  have zz := Nat.mul_le_mul_left A (show 2*s+2≤(d-2)*p by omega)
  have ep := congrArg (fun n : Nat=>A*p*n) de
  have rel : d≤2*A := by dsimp [A]; omega
  nlinarith only [h4,h5,zz,ep,rel]

private theorem quotient_limits (n P : Nat) (pos : 0<P) :
    P*(n/P) ≤ n ∧ n+1≤P*(n/P+1) := by
  have a:=Nat.mod_add_div n P
  have b:=Nat.mod_lt n pos
  rw [Nat.mul_add,Nat.mul_one]; omega

private theorem ceil_prev {n P : Nat} (pos : 0<P) (pn : 0<n) :
    P*(ceilQ P n-1)<n := by
  have u:=Nat.mod_add_div n P
  have v:=Nat.mod_lt n pos
  unfold ceilQ
  by_cases eq : n%P=0
  · simp only [eq,if_true,Nat.add_zero] at *
    have hq : 0<n/P := by
      by_contra e; have zz : n/P=0 := Nat.eq_zero_of_not_pos e
      simp [zz] at u; omega
    have m:=congrArg (fun a : Nat=>P*a) (show n/P-1+1=n/P by omega)
    simp only [Nat.mul_add,Nat.mul_one] at m
    omega
  · simp only [eq,if_false,Nat.add_sub_cancel]
    omega

private theorem rounded {P p s x j S X a b : Nat}
    (hp : p+1≤P*(j+1)) (hs : s+1≤P*(S+1))
    (hx : P*(X-1)<x) (ha : 0<a) (bound : a*x < b*(s+p)) :
    a*(X-1) < b*(S+j+2) := by
  have left:= Nat.mul_lt_mul_of_pos_left hx ha
  have right:= Nat.mul_le_mul_left b (show s+p≤P*(S+j+2) by nlinarith only [hp,hs])
  have final : P*(a*(X-1))<P*(b*(S+j+2)) := by nlinarith only [left,bound,right]
  exact Nat.lt_of_mul_lt_mul_left final

private theorem far_ratio {A p s x a b : Nat} (ha : 0<a) (hp : 0<A*p)
    (near : A*p*x < A*(p+1)*(s+p)+x)
    (ratio : a*(A*(p+1))≤b*(A*p-1)) : a*x<b*(s+p) := by
  have eq : A*p-1+1=A*p := by omega
  rw [←eq,Nat.add_mul,Nat.one_mul] at near
  have h:=Nat.mul_lt_mul_of_pos_left (show (A*p-1)*x<A*(p+1)*(s+p) by omega) ha
  have u:=Nat.mul_le_mul_right (s+p) ratio
  have final : (A*p-1)*(a*x)<(A*p-1)*(b*(s+p)) := by nlinarith only [h,u]
  exact Nat.lt_of_mul_lt_mul_left final

/-- A nonfar root beyond the no-cost dense band has a controlled ratio at
its leading scale. The scale P is either one or at least the arity, including
every power of d. The result compares actual even-subtree counts. -/
theorem outer_terminal {d p s x P : Nat} (hd : 12≤d) (hp : 3≤p)
    (sx : s≤x) (near : (d-1)*p*x < (d-1)*(p+1)*(s+p)+x)
    (dense : d*(p+1)≤2*x) (scale : P=1 ∨ d≤P)
    (jl : 1≤p/P) (jh : p/P<d) :
    let F:=evenCount d (by omega)
    let j:=p/P
    let S:=s/P
    let X:=ceilQ P x
    100*10001*(F (j+1) X*F j S) ≤ 197*10000*(F j X*F (j+1) S) := by
  let j:=p/P
  let S:=s/P
  let X:=ceilQ P x
  let A:=d-1
  have PP : 0<P := by rcases scale with rfl|hh <;> omega
  have support:=under_floor hd hp near dense
  have pBounds:= quotient_limits p P PP
  have sBounds:= quotient_limits s P PP
  have hd2 : 10≤d-2 := by omega
  have s5p : 5*p≤s := by have := Nat.mul_le_mul_right p hd2; omega
  have xp : 0<x := by omega
  have xm : P*(X-1)<x := ceil_prev PP xp
  have sm : S≤X := by
    have zz:=Nat.div_le_div_right (c:=P) sx
    dsimp [S,X,ceilQ]; omega
  have PJ : P*j≤p := pBounds.1
  have pNext : p+1≤P*(j+1) := pBounds.2
  have sNext : s+1≤P*(S+1) := sBounds.2
  have ssup : (d-2)*j ≤ 2*S+1 := by
    have v:=Nat.mul_le_mul_left (d-2) PJ
    have final : P*((d-2)*j) < P*(2*(S+1)) := by nlinarith only [v,support,sNext]
    have := Nat.lt_of_mul_lt_mul_left final
    omega
  have j5 : 5*j≤S := by have := Nat.mul_le_mul_right j hd2; omega
  have aa : 11≤A := by dsimp [A]; omega
  have ap : 0<A*p := Nat.mul_pos (by omega) (by omega)
  have pred : A*p-1+1=A*p := by omega
  change A*p*x < A*(p+1)*(s+p)+x at near
  have rat20 (p24 : 24≤p) : 20*x<21*(s+p) := by
    apply far_ratio (by decide) ap near
    have h:=Nat.mul_le_mul_left A p24
    nlinarith only [h,aa,pred]
  have S0 : 0<S := by dsimp only [j] at j5; omega
  let F:=evenCount d (by omega)
  change 100*10001*(F (j+1) X*F j S)≤197*10000*(F j X*F (j+1) S)
  by_cases jj : 3≤j
  · have geo : 20*X≤33*S := by
      rcases scale with rfl|big
      · have outer : 8*x<11*(s+p) := by
          apply far_ratio (by decide) ap near
          have v:=Nat.mul_le_mul_left A hp
          nlinarith only [v,pred,aa]
        simp only [S,X,ceilQ,Nat.div_one,Nat.mod_one,if_true,Nat.add_zero]
        omega
      · have v:=Nat.mul_le_mul big jj
        have p24:=show 24≤p by have w:=Nat.mul_le_mul_right 3 hd; omega
        have gg:=rounded pNext sNext xm (by decide) (rat20 p24)
        omega
    have g:=leading_star (S:=S) (X:=X) hd jj jh ssup geo
    change 10*10001*(F (j+1) X*F j S)≤19*10000*(F j X*F (j+1) S) at g
    omega
  have big : d≤P := by
    rcases scale with rfl|h
    · simp only [j,Nat.div_one] at jj; omega
    · exact h
  have P12 : 12≤P := by omega
  by_cases two : j=2
  · have p24 : 24≤p := by rw [two] at PJ; omega
    have geo:=rounded pNext sNext xm (by decide) (rat20 p24)
    rw [two] at j5 geo ⊢
    have gg:=leading_two hd (by omega : 10≤S) sm (by omega : 20*X≤21*(S+4)+20)
    change 10*10001*(F 3 X*F 2 S)≤19*10000*(F 2 X*F 3 S) at gg
    change 100*10001*(F 3 X*F 2 S)≤197*10000*(F 2 X*F 3 S)
    omega
  have one : j=1 := by dsimp only [j] at *; omega
  rw [one] at j5 PJ ⊢
  have p12 : 12≤p := by simp only [Nat.mul_one] at PJ; omega
  have r : 131*x<143*(s+p) := by
    apply far_ratio (by decide) ap near
    have v:=Nat.mul_le_mul_left A p12
    nlinarith only [v,pred,aa]
  have short : 10*p≤2*s+1 := by
    exact (Nat.mul_le_mul_right p hd2).trans support
  have last : 120*(s+p)≤P*(144*(S+1)+1) := by
    nlinarith only [sNext,P12,short]
  have low:=Nat.mul_lt_mul_of_pos_left xm (by decide : 0<131)
  have next:=Nat.mul_lt_mul_of_pos_right (lt_trans low r) (by decide : 0<120)
  have high:=Nat.mul_le_mul_left 143 last
  have final : P*(131*120*(X-1))<P*(143*(144*(S+1)+1)) := by nlinarith only [next,high]
  exact leading_one hd (by omega) sm (Nat.lt_of_mul_lt_mul_left final).le

end Dary.CertStarTilt
