import Dary.CarryTailRates
namespace Dary.Carry.Tail
open Profile Root Root.Scale

theorem rounded_ratio {p s x P a b : ℕ} (pp : 0<P) (aa : 0<a) (near : a*x<b*(s+p)) :
    a*ceilQ P x≤b*(s/P+p/P+2)+a := by
  let X:=ceilQ P x
  have floor (v : ℕ) : v<P*(v/P+1) := by
    have z:=Nat.mod_add_div v P
    have r:=Nat.mod_lt v pp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have val : X≤x/P+1 := by dsimp [X,ceilQ]; split <;> omega
  have left : P*(X-1)≤x := by
    have prev : X-1≤x/P := by simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right val 1
    have h:=Nat.mul_le_mul_left P prev
    exact h.trans (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self x P)
  have right : s+p≤P*(s/P+p/P+2) := by
    have l:=floor s
    have r:=floor p
    nlinarith only [l,r]
  have h0:=Nat.mul_le_mul_left a left
  have h1:=Nat.mul_le_mul_left b right
  have total : P*(a*(X-1))≤P*(b*(s/P+p/P+2)) := by nlinarith only [h0,near,h1]
  have reduced:=Nat.le_of_mul_le_mul_left total pp
  by_cases z : X=0
  · change a*X≤_; rw [z,Nat.mul_zero]; omega
  · have e:=congrArg (fun i=>a*i) (show X=X-1+1 by omega)
    simp only [Nat.mul_add,Nat.mul_one] at e
    change a*X≤_; omega

theorem floor_room {p s P G : ℕ} (pp : 0<P) (large : G*p≤s) : G*(p/P)≤s/P := by
  apply (Nat.le_div_iff_mul_le pp).2
  have z:=Nat.mul_le_mul_left G (Nat.div_mul_le_self p P)
  rw [Nat.mul_assoc]
  exact z.trans large

theorem zoom_spread {d K p s x h : ℕ} (hd : 3≤d) (dhi : d≤11) (prior : EarlierColumns d (by omega) K)
    (pk : p+1<K) (sx : s≤x) (pj : 0<p/d^h) (spec : d=3 → 2≤p/d^h)
    (room : 24≤d*(p/d^h)) (support : p/d^h<s/d^h)
    (size : (((ceilQ (d^h) x-s/d^h:ℕ):ℚ))*stepRate (p/d^h:ℕ) (s/d^h:ℕ)≤11/20) :
    widthRatio (evenCount d (by omega)) p x≤(9/5:ℚ)*widthRatio (evenCount d (by omega)) p s := by
  let J:=p/d^h
  let S:=s/d^h
  let X:=ceilQ (d^h) x
  let F:=evenCount d (show 2≤d by omega)
  have SX : S≤X := by
    have hm:=Nat.div_le_div_right (c:=d^h) sx; dsimp [S,X,ceilQ]; omega
  have zp : 0≤stepRate J S := stepRate_nonneg (Nat.cast_nonneg _) (by exact_mod_cast support)
  have spread:=source_spread (show 2≤d by omega) prior pj (by have :=Nat.div_le_self p (d^h); omega : J+1<K) support SX
  have reserve:=ternary_spread_constant (X-S) zp size
  have nn : 0≤widthRatio F J S := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bound : (1000001/1000000:ℚ)*widthRatio F J X≤(9/5:ℚ)*widthRatio F J S := by
    have z:=mul_le_mul_of_nonneg_left spread (by norm_num : (0:ℚ)≤1000001/1000000)
    change (1000001/1000000:ℚ)*widthRatio F J X≤1000001/1000000*((1+stepRate J S)^(X-S)*widthRatio F J S) at z
    have h:=mul_le_mul_of_nonneg_right reserve nn
    linarith only [z,h]
  have lower:=width_bounds hd prior h p s pk pj spec support
  have upper:=width_bounds hd prior h p x pk pj spec (support.trans_le (Nat.div_le_div_right sx))
  exact cancel_width_budget (vpos:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (zero_le_one.trans (perturb_one_le d h p)) (digitProduct_pos (by omega) _ _).le
    (by norm_num) (by norm_num) upper.2 lower.1 (compact_error hd dhi room rfl) bound

/-- Integer cutoffs give a terminal leading digit at most 32 in every residual
arity. At arity three the stronger minimum 8 is needed for its shorter tail. -/
def floorWidth (d : ℕ) := if d≤3 then 8 else if d=4 then 6 else if d=5 then 5 else if d≤7 then 4 else 3

theorem floorWidth_bounds {d : ℕ} (hd : 3≤d) (dhi : d≤11) :
    3≤floorWidth d ∧ 24≤d*floorWidth d ∧ d*floorWidth d≤33 := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl := (show d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 by omega) <;> decide

theorem scaled_four {d K p s x : ℕ} (hd : 4≤d) (dhi : d≤11) (prior : EarlierColumns d (by omega) K)
    (pk : p+1<K) (pmin : d*floorWidth d≤p) (large : 24*p≤s) (sx : s≤x)
    (near : (d-1)*p*x<(d-1)*(p+1)*(s+p)+x) :
    widthRatio (evenCount d (by omega)) p x≤(9/5:ℚ)*widthRatio (evenCount d (by omega)) p s := by
  obtain ⟨jw,lo,hi⟩:=floorWidth_bounds (by omega : 3≤d) dhi
  have pj:=Nat.mul_le_mul_right (floorWidth d) (show 1≤d by omega)
  simp only [Nat.one_mul] at pj
  obtain ⟨h,jlo,jhi⟩:=exists_terminal_scale (show 2≤d by omega) (by omega : 0<floorWidth d) (pj.trans pmin)
  let P:=d^h
  let J:=p/P
  let S:=s/P
  let X:=ceilQ P x
  have pp : 0<P := Nat.pow_pos (by omega)
  have Js : 3≤J := jw.trans jlo
  have Jhi : J≤32 := by dsimp only [J,P]; omega
  have Jroom := lo.trans (Nat.mul_le_mul_left d jlo)
  have SS : 24*J≤S := floor_room pp large
  have GG : 16*x<17*(s+p) := by
    let A:=d-1
    have ap : 0<A*p := Nat.mul_pos (by dsimp [A]; omega) (by omega)
    apply CertStarTilt.far_ratio (by decide) ap near
    have pred : A*p-1+1=A*p := by omega
    have p24 : 24≤p := lo.trans pmin
    have hA : 3≤A := by dsimp [A]; omega
    have e:=Nat.mul_le_mul (show 8≤p-16 by omega) hA
    have ep:=congrArg (fun v=>A*v) (show p-16+16=p by omega)
    dsimp only at ep
    nlinarith only [e,ep,pred]
  have ceilbound:=rounded_ratio pp (by decide) GG
  change 16*X≤17*(S+J+2)+16 at ceilbound
  apply zoom_spread (h:=h) (by omega) dhi prior pk sx (by omega : 0<J) (by omega) Jroom (by omega : J<S)
  have hgap : ((X-S:ℕ):ℚ)≤(1/6:ℚ)*S := by
    have h : 6*(X-S)≤S := by omega
    have hc : (6:ℚ)*(X-S:ℕ)≤S := by exact_mod_cast h
    linarith
  exact rate_budget (G:=24) (by exact_mod_cast (show 0<J by omega)) (by norm_num)
    (by exact_mod_cast SS) (Nat.cast_nonneg _) hgap (by norm_num) (by norm_num)
    (by have h : (J:ℚ)≤32 := by exact_mod_cast Jhi
        linarith)

theorem scaled_three {K p s x : ℕ} (prior : EarlierColumns 3 (by decide) K)
    (pk : p+1<K) (hp : 24≤p) (large : 12*p≤s) (sx : s≤x)
    (near : 2*p*x<2*(p+1)*(s+p)+x) :
    widthRatio (evenCount 3 (by decide)) p x≤(9/5:ℚ)*widthRatio (evenCount 3 (by decide)) p s := by
  obtain ⟨h,jlo,jhi⟩:=exists_terminal_scale (d:=3) (by decide) (by decide : 0<8) (by omega : 8≤p)
  let P:=3^h
  let J:=p/P
  let S:=s/P
  let X:=ceilQ P x
  have pp : 0<P := Nat.pow_pos (by decide)
  have js : 8≤J := jlo
  have js' : J≤23 := by dsimp [J,P]; omega
  have ss : 12*J≤S := floor_room pp large
  have GG : 47*x<50*(s+p) :=
    CertStarTilt.far_ratio (a:=47) (b:=50) (by decide) (by omega) near (by omega)
  have ceilbound:=rounded_ratio pp (by decide) GG
  change 47*X≤50*(S+J+2)+47 at ceilbound
  apply zoom_spread (h:=h) (by decide) (by decide) prior pk sx (by omega : 0<J) (by omega : 3=3 → 2≤J)
    (by omega : 24≤3*J) (by omega : J<S)
  have gap : ((X-S:ℕ):ℚ)≤(93/500:ℚ)*S := by
    have hh : 500*(X-S)≤93*S := by omega
    have H : (500:ℚ)*(X-S:ℕ)≤93*S := by exact_mod_cast hh
    linarith
  exact rate_budget (G:=12) (by exact_mod_cast (show 0<J by omega)) (by norm_num)
    (by exact_mod_cast ss) (Nat.cast_nonneg _) gap (by norm_num) (by norm_num)
    (by have h : (J:ℚ)≤23 := by exact_mod_cast js'
        linarith)

end Dary.Carry.Tail
