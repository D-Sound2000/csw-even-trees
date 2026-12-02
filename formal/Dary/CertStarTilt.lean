import Dary.RootZoom
import Dary.LeafStar
import Dary.RootPower

namespace Dary.CertStarTilt
open Profile
open Root.Factorial (Row point reinsert point_first)
open Root.Zoom (mass high_mass low_mass)

def slots (l h q : Nat) : List Row := List.replicate l (1,q) ++ List.replicate h (1,q+1)

private theorem expose (l h q : Nat) : (slots (l+1) (h+1) q).Perm ((1,q)::(1,q+1)::slots l h q) := by
  simp only [slots,List.replicate_succ,List.cons_append]
  exact List.perm_middle.cons _

private theorem grouped_mass (w : Row → Nat) (l h q j : Nat) :
    mass w (slots (l+1) (h+1) q) j =
      (l+1)*w (1,q)*marks ((1,q+1)::slots l h q) j +
      (h+1)*w (1,q+1)*marks ((1,q)::slots l h q) j := by
  let xs := slots (l+1) (h+1) q
  let core := slots l h q
  let f (x : Row) := w x * (if x=(1,q) then marks ((1,q+1)::core) j else marks ((1,q)::core) j)
  have change : (point xs).map (fun p => w p.1*marks p.2 j) = (point xs).map (fun p => f p.1) := by
    apply List.map_congr_left
    intro z hz
    have perm := reinsert hz
    have mem : z.1 ∈ xs := perm.mem_iff.mpr (by simp)
    have either : z.1=(1,q) ∨ z.1=(1,q+1) := by
      simp only [xs,slots,List.mem_append,List.mem_replicate] at mem
      rcases mem with ⟨_,a⟩|⟨_,a⟩ <;> simp_all
    rcases either with eq|eq
    · have washed : z.2.Perm ((1,q+1)::core) := by
        rw [eq] at perm
        exact (perm.symm.trans (expose l h q)).cons_inv
      simp only [f,eq,if_true,marks_perm washed j]
    · have washed : z.2.Perm ((1,q)::core) := by
        rw [eq] at perm
        exact (perm.symm.trans ((expose l h q).trans (List.Perm.swap _ _ _))).cons_inv
      have diff : ((1,q+1) : Row) ≠ (1,q) := by simp
      simp only [f,eq,if_neg diff,marks_perm washed j]
  change ((point xs).map _).sum = _
  rw [change]
  have fst : (point xs).map (fun p => f p.1) = xs.map f := by
    calc
      _ = ((point xs).map Prod.fst).map f := (List.map_map).symm
      _ = _ := by rw [point_first]
  rw [fst]
  simp [xs,f,core,slots,List.map_replicate,Carry.sum_append_nat,Carry.sum_replicate_nat,Nat.mul_assoc]

private theorem length_slots (l h q : Nat) : (slots l h q).length=l+h := by simp [slots]

/-- Exact loss in the size-weighted extension bound for mixed balanced slots. -/
theorem mixed_identity (l h q t : Nat) :
    let d:=l+1+(h+1)
    let j:=t+1
    let n:=(l+1)*q+(h+1)*(q+1)
    let S:=slots (l+1) (h+1) q
    d*(j+1)*marks S (j+1)+(l+1)*(h+1)*marks (slots l h q) t = (d-j)*n*marks S j := by
  let S:=slots (l+1) (h+1) q
  let d:=l+1+(h+1)
  let j:=t+1
  let n:=(l+1)*q+(h+1)*(q+1)
  let E:=marks (slots l h q)
  have high := (high_mass S j).symm.trans (grouped_mass Prod.snd l h q j)
  have low := (low_mass S j).symm.trans (grouped_mass Prod.fst l h q j)
  rw [length_slots] at low
  simp only [j,marks_cons_succ,Nat.one_mul] at high low
  change (j+1)*marks S (j+1) = (l+1)*q*(E (t+1)+(q+1)*E t)+(h+1)*(q+1)*(E (t+1)+q*E t) at high
  change (d-j)*marks S j = (l+1)*1*(E (t+1)+(q+1)*E t)+(h+1)*1*(E (t+1)+q*E t) at low
  change d*(j+1)*marks S (j+1)+(l+1)*(h+1)*E t=(d-j)*n*marks S j
  calc
    _ = d*((j+1)*marks S (j+1))+(l+1)*(h+1)*E t := by ring1
    _ = n*((d-j)*marks S j) := by rw [high,low]; dsimp only [d,n]; ring1
    _ = _ := by ring1

/-- Either distinguishing a marked slot or distinguishing an unmarked slot
bounds the exact loss term. Both counts include every repeated slot. -/
theorem mixed_remainder (l h q t : Nat) :
    let d:=l+1+(h+1)
    let j:=t+1
    let S:=slots (l+1) (h+1) q
    d*q*marks (slots l h q) t ≤ min j (d-j)*marks S j := by
  let S:=slots (l+1) (h+1) q
  let d:=l+1+(h+1)
  let j:=t+1
  let E:=marks (slots l h q)
  have high := (high_mass S t).symm.trans (grouped_mass Prod.snd l h q t)
  have low := (low_mass S j).symm.trans (grouped_mass Prod.fst l h q j)
  rw [length_slots] at low
  have lower (a : Nat) : E t ≤ marks ((1,a)::slots l h q) t := by
    cases t with
    | zero => simp [E]
    | succ t => simp [E]
  have hm := Nat.mul_le_mul_left ((l+1)*q) (lower (q+1))
  have hn := Nat.mul_le_mul (show (h+1)*q ≤ (h+1)*(q+1) by
      exact Nat.mul_le_mul_left _ (by omega)) (lower q)
  have x : d*q*E t ≤ j*marks S j := by
    change (t+1)*marks S (t+1) = _ at high
    change (l+1+(h+1))*q*E t ≤ (t+1)*marks S (t+1)
    rw [high]
    calc
      _ = (l+1)*q*E t+(h+1)*q*E t := by ring1
      _ ≤ _ := Nat.add_le_add hm hn
  have y : d*q*E t ≤ (d-j)*marks S j := by
    change (d-j)*marks S j = _ at low
    rw [low]
    simp only [marks_cons_succ, j, Nat.one_mul, Nat.mul_one, Prod.fst,Prod.snd]
    dsimp only [d,E]
    nlinarith only
  change d*q*E t ≤ min j (d-j)*marks S j
  rcases le_total j (d-j) with hj|hj
  · simpa only [Nat.min_eq_left hj] using x
  · simpa only [Nat.min_eq_right hj] using y


private theorem homogeneous_equation (d q j : Nat) :
    (j+1)*marks (slots d 0 q) (j+1) = q*(d-j)*marks (slots d 0 q) j := by
  have bounds (r : Row) (h : r ∈ slots d 0 q) : r = (1,q) := by
    simp only [slots,List.replicate_zero,List.append_nil,List.mem_replicate] at h
    exact h.2
  have t := Root.Zoom.adjacent_sandwich (slots d 0 q) j q 1 q 1 (by
    intro r h; rw [bounds r h];simp) (by intro r h;rw [bounds r h];simp)
  rw [length_slots] at t
  simp only [Nat.add_zero,Nat.one_mul,Nat.mul_assoc] at t ⊢
  exact le_antisymm t.2 t.1

private theorem product_bound (a b : Nat) : 4*a*b ≤ (a+b)*(a+b) := by
  rcases le_total a b with ab|ba
  · let c:=b-a
    have ac : c+a=b := Nat.sub_add_cancel ab
    rw [←ac]
    nlinarith only [Nat.zero_le (c*c)]
  · let c:=a-b
    have bc : c+b=a := Nat.sub_add_cancel ba
    rw [←bc]
    nlinarith only [Nat.zero_le (c*c)]

/-- Both estimates have been cleared of denominators. The lower bound stays
valid at q=0 while the upper bound includes stars with a vacant slot. -/
theorem slot_bounds (l h q t : Nat) (hl : 0 < l) :
    let d:=l+h
    let j:=t+1
    let n:=l*q+h*(q+1)
    let C:=marks (slots l h q)
    d*(j+1)*C (j+1) ≤ (d-j)*n*C j ∧
      4*q*((d-j)*n*C j) ≤ 4*q*(d*(j+1)*C (j+1)) + d*min j (d-j)*C j := by
  cases h with
  | zero =>
    dsimp only
    simp only [Nat.add_zero,Nat.zero_mul]
    have hh := homogeneous_equation l q (t+1)
    have e : l*(t+1+1)*marks (slots l 0 q) (t+1+1) =
        (l-(t+1))*(l*q)*marks (slots l 0 q) (t+1) := by
      rw [Nat.mul_assoc,hh]
      ring1
    rw [e]
    omega
  | succ h =>
    obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
    let d := L+1+(h+1)
    let C := marks (slots (L+1) (h+1) q)
    let E := marks (slots L h q) t
    let j := t+1
    let n := (L+1)*q+(h+1)*(q+1)
    have eq : d*(j+1)*C (j+1)+(L+1)*(h+1)*E = (d-j)*n*C j := mixed_identity L h q t
    have r : d*q*E ≤ min j (d-j)*C j := mixed_remainder L h q t
    have range : 4*(L+1)*(h+1) ≤ d*d := product_bound _ _
    have loss : 4*q*((L+1)*(h+1)*E) ≤ d*min j (d-j)*C j := by
      calc
        _ = (4*(L+1)*(h+1))*(q*E) := by ring1
        _ ≤ (d*d)*(q*E) := Nat.mul_le_mul_right _ range
        _ = d*(d*q*E) := by ring1
        _ ≤ d*(min j (d-j)*C j) := Nat.mul_le_mul_left _ r
        _ = _ := by ring1
    change d*(j+1)*C (j+1) ≤ (d-j)*n*C j ∧ _
    refine ⟨by omega,?_⟩
    change 4*q*((d-j)*n*C j) ≤ 4*q*(d*(j+1)*C (j+1))+d*min j (d-j)*C j
    rw [←eq,Nat.mul_add]
    omega

theorem balanced_cross_bounds {d j n : Nat} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    let C := fun i => Root.Star.elem i (capacities d n)
    d*(j+1)*C (j+1) ≤ (d-j)*n*C j ∧
      4*(n/d)*((d-j)*n*C j) ≤ 4*(n/d)*(d*(j+1)*C (j+1)) + d*min j (d-j)*C j := by
  let q:= n/d
  let r:= n%d
  let l:= d-r
  have lt : r<d := Nat.mod_lt n (by omega)
  have count : l+r=d := Nat.sub_add_cancel lt.le
  have size : l*q+r*(q+1)=n := by
    have div := Nat.mod_add_div n d
    change r+d*q=n at div
    calc
      _ = r+(l+r)*q := by ring1
      _ = _ := by rw [count,div]
  have row : (capacities d n).map (fun v => ((1:Nat),v)) = slots l r q := by
    simp [capacities,slots,l,r,q,List.map_replicate]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have b := slot_bounds l r q t (by dsimp [l]; omega)
  simp only [count,size] at b
  simpa only [Root.Star.elem,row] using b

theorem star_rec {d j : Nat} (hd : 2 ≤ d) (hj : 2 ≤ j) (jd : j ≤ d) (n : Nat) :
    evenCount d hd j n = ((capacities d n).map (evenCount d hd j)).sum +
      Root.Star.elem j (capacities d n) := by
  calc
    _ = Root.partitionScore d hd j (capacities d n) := Carry.evenCount_score hd hj n
    _ = _ := Root.Star.score_star hd hj jd (capacities_length d n (by omega))

private theorem smaller {d n x : Nat} (hd : 2 ≤ d) (hn : 2 ≤ n) (hx : x ∈ capacities d n) : x<n := by
  by_cases large : d<n
  · exact capacities_strict d n hd large hx
  by_cases eq : n=d
  · subst n
    have d0 : 0 < d := by omega
    simpa [capacities,Nat.div_self d0] using
      (show x ∈ capacities d d → x < d by
        simp [capacities,Nat.div_self d0]
        omega) hx
  have sn : n<d := by omega
  simp only [capacities,Nat.div_eq_of_lt sn,Nat.mod_eq_of_lt sn,List.mem_append,List.mem_replicate] at hx
  rcases hx with h|h <;> omega

private theorem sum_scale_map {α : Type} (xs : List α) (a b : Nat) (f g : α → Nat)
    (H : ∀ v ∈ xs, a*f v ≤ b*g v) : a*(xs.map f).sum ≤ b*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (H h (by simp)) (ih fun x hx => H x (by simp [hx]))

/-- The full adjacent star count ratio, including copies confined to a
child. The proof is independent of conjectural optimality for any width. -/
theorem upper {d j : Nat} (hd : 2 ≤ d) (hj : 2 ≤ j) (jd : j < d) (n : Nat) :
    d*(j+1)*evenCount d hd (j+1) n ≤ (d-j)*n*evenCount d hd j n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2
    · rw [evenCount_past d hd (by omega : n<j+1)]
      simp
    have within := sum_scale_map (capacities d n) (d*(j+1)) ((d-j)*n)
      (evenCount d hd (j+1)) (evenCount d hd j) (by
        intro v hv
        have vn := smaller hd (by omega) hv
        exact (ih v vn).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vn.le)))
    have cross := (balanced_cross_bounds (n:=n) hd (show 1 ≤ j by omega)).1
    rw [star_rec hd (by omega : 2 ≤ j+1) (by omega),star_rec hd hj jd.le]
    simpa only [Nat.mul_add] using Nat.add_le_add within cross


theorem profile_choose {d j : Nat} (hd : 2 ≤ d) (hj : 0 < j) (n : Nat) :
    evenCount d hd j n ≤ n.choose j := by
  classical
  by_cases zero : n = 0
  · subst n
    rw [evenCount_past d hd hj]; exact Nat.zero_le _
  let t := evenTree d n hd (by omega)
  let p := evenTree d j hd hj
  have h : copies p t ≤ (leaves t).choose (leaves p) := by
    rw [copies,←selectionSize_card]
    apply Finset.card_le_card
    intro s hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,matches_card (Finset.mem_filter.mp hs).2⟩
  simpa only [t,p,leaves_evenTree,Root.copies_even_eq_evenCount] using h

private theorem four_power {q j : Nat} (qpos : 0 < q) (jq : j ≤ q+1) :
    (q+1)^j ≤ 4*q^j := by
  have bigQ := Root.Power.star_power (j:=q+1) (by omega)
  push_cast at bigQ
  rw [add_sub_cancel_right] at bigQ
  have big : (q+1)^(q+1) ≤ 4*q^(q+1) := by exact_mod_cast bigQ
  let m:=q+1-j
  have jp : j+m=q+1 := by dsimp [m]; omega
  apply Nat.le_of_mul_le_mul_right (c:=q^m) _ (Nat.pow_pos qpos)
  calc
    _ ≤ (q+1)^j*(q+1)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
    _ = (q+1)^(q+1) := by rw [←Nat.pow_add,jp]
    _ ≤ 4*q^(q+1) := big
    _ = _ := by rw [←jp,Nat.pow_add]; ring1

private theorem factorial_reserve {d j : Nat} (hd : 12 ≤ d) (hj : 3 ≤ j) (jd : j ≤ d) :
    110*d ≤ j.factorial*d.choose j := by
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  induction j,hj using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul (show 10 ≤ d-2 by omega) (show 11 ≤ d-1 by omega)
    calc
      _ = (10*11)*d := by ring1
      _ ≤ ((d-2)*(d-1))*d := Nat.mul_le_mul_right _ h
      _ = _ := by simp [Nat.descFactorial_succ]; ring1
  | succ j hj ih =>
    have H := ih (by omega)
    rw [Nat.descFactorial_succ]
    have scale := Nat.mul_le_mul_right (d.descFactorial j) (show 1 ≤ d-j by omega)
    exact H.trans (by simpa using scale)

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (a b : Nat)
    (H : ∀ x ∈ xs, a*f x ≤ b) : a*(xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    simpa only [Nat.add_comm] using Nat.add_le_add (H h (by simp)) (ih fun x hx => H x (by simp [hx]))

theorem within_factor {d j : Nat} (hd : 12 ≤ d) (hj : 3 ≤ j) (jd : j ≤ d) (n : Nat) :
    let C := Root.Star.elem j (capacities d n)
    let W := ((capacities d n).map (evenCount d (by omega) j)).sum
    110*W ≤ 4*C := by
  have hd' : 2 ≤ d := by omega
  let q:=n/d
  let X:=capacities d n
  let F:=evenCount d hd'
  let C:=Root.Star.elem j X
  let W:=(X.map (F j)).sum
  have caps (x : Nat) (hx : x ∈ X) : q ≤ x ∧ x ≤ q+1 := by
    simp only [X,capacities,List.mem_append,List.mem_replicate] at hx
    rcases hx with ⟨_,h⟩|⟨_,h⟩ <;> dsimp [q] <;> omega
  change 110*W ≤ 4*C
  by_cases supported : j ≤ q+1
  · have Wbound := sum_bound X (F j) j.factorial ((q+1)^j) (by
      intro x hx
      have H := Nat.mul_le_mul_left j.factorial (profile_choose hd' (j:=j) (by omega) x)
      rw [←Nat.descFactorial_eq_factorial_mul_choose] at H
      exact H.trans ((Nat.descFactorial_le_pow x j).trans (Nat.pow_le_pow_left (caps x hx).2 j)))
    rw [show X.length=d from capacities_length d n (by omega)] at Wbound
    have Cbound := Root.Star.elem_lower j q X (fun x hx => (caps x hx).1)
    rw [show X.length=d from capacities_length d n (by omega)] at Cbound
    change d.choose j*q^j ≤ C at Cbound
    have res := factorial_reserve hd hj jd
    have power := four_power (j:=j) (by omega : 0<q) supported
    apply Nat.le_of_mul_le_mul_left (c:=j.factorial) _ (Nat.factorial_pos _)
    calc
      _ = 110*(j.factorial*W) := by ring1
      _ ≤ 110*(d*(q+1)^j) := Nat.mul_le_mul_left _ Wbound
      _ ≤ 110*(d*(4*q^j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power)
      _ = (110*d)*(4*q^j) := by ring1
      _ ≤ (j.factorial*d.choose j)*(4*q^j) := Nat.mul_le_mul_right _ res
      _ = j.factorial*(4*(d.choose j*q^j)) := by ring1
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Cbound)
  · have Z := sum_bound X (F j) 1 0 (by
      intro x hx
      have h := (caps x hx).2
      simp only [Nat.one_mul,F,evenCount_past d hd' (show x<j by omega),Nat.le_refl])
    simp only [Nat.one_mul,Nat.mul_zero] at Z
    change W ≤ 0 at Z
    have : W=0 := by omega
    simp [this]


/-- Discrete geometry for the small quotient q=1 is the reason for separating
the third and fourth star widths. All q≥2 use the same comparison. -/
theorem tilt_budget {d j n : Nat} (hd : 12 ≤ d) (hj : 3 ≤ j) (jd : j < d)
    (support : (d-2)*j ≤ 2*n+1) : 3*d*min j (d-j) ≤ (n/d)*((d-j)*n) := by
  let q:=n/d
  have hr := Nat.mod_lt n (show 0<d by omega)
  have hdiv := Nat.mod_add_div n d
  have dsub : d-2+2=d := Nat.sub_add_cancel (by omega)
  have base := Nat.mul_le_mul_left (d-2) hj
  have nd : d ≤ n := by omega
  by_cases qq : 2 ≤ q
  · have n2 : 2*d ≤ n := (Nat.le_div_iff_mul_le (by omega : 0<d)).mp qq
    have nq : 4*d ≤ q*n := by nlinarith only [Nat.mul_le_mul qq n2]
    have below := Nat.min_le_right j (d-j)
    calc
      _ ≤ (4*d)*(d-j) := Nat.mul_le_mul (by omega) below
      _ ≤ (q*n)*(d-j) := Nat.mul_le_mul_right _ nq
      _ = _ := by dsimp [q];ring1
  · have one : q=1 := by
      have lo : 1≤q := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (by simpa)
      omega
    have n2 : n<2*d := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mp (by omega : q<2)
    have j4 : j ≤ 4 := by
      by_contra! h
      have five := Nat.mul_le_mul_left (d-2) (show 5≤j by omega)
      omega
    change 3*d*min j (d-j) ≤ q*((d-j)*n)
    rw [one,Nat.one_mul]
    have small := Nat.mul_le_mul_left (3*d) (Nat.min_le_left j (d-j))
    apply le_trans small
    rcases (show j=3 ∨ j=4 by omega) with h|h
    · subst j
      have bound := Nat.mul_le_mul (show 9 ≤ d-3 by omega) nd
      nlinarith only [bound]
    · subst j
      have half : 3*d ≤ 2*n := by omega
      have bound := Nat.mul_le_mul_right n (show 8 ≤ d-4 by omega)
      omega

/-- Quantitative lower companion to upper for every leading digit j≥3.
The estimate is in natural numbers and uses the actual profile in the even host. -/
theorem lower {d j n : Nat} (hd : 12 ≤ d) (hj : 3 ≤ j) (jd : j < d)
    (support : (d-2)*j ≤ 2*n+1) :
    1210*((d-j)*n)*evenCount d (by omega) j n ≤
      1368*(d*(j+1))*evenCount d (by omega) (j+1) n := by
  have hd' : 2 ≤ d := by omega
  let F:=evenCount d hd'
  let X:=capacities d n
  let C (t : Nat) := Root.Star.elem t X
  let q:=n/d
  let W:=(X.map (F j)).sum
  let A:=(d-j)*n
  let B:=d*(j+1)
  have tilt : 4*q*(A*C j) ≤ 4*q*(B*C (j+1))+d*min j (d-j)*C j :=
    (balanced_cross_bounds hd' (by omega : 1 ≤ j)).2
  have budget : 3*d*min j (d-j) ≤ q*A := tilt_budget hd hj jd support
  have p : 0<q := by
    have base := Nat.mul_le_mul_left (d-2) hj
    have nd : d ≤ n := by omega
    exact Nat.div_pos nd (by omega)
  have small : 11*(A*C j) ≤ 12*(B*C (j+1)) := by
    apply Nat.le_of_mul_le_mul_left (c:=q) _ p
    have h := Nat.mul_le_mul_left 3 tilt
    have g := Nat.mul_le_mul_right (C j) budget
    nlinarith only [h,g]
  have loss : 110*W ≤ 4*C j := within_factor hd hj jd.le n
  have fj : F j n=W+C j := star_rec hd' (by omega) jd.le n
  have fg : C (j+1) ≤ F (j+1) n := by
    have rec := star_rec hd' (by omega : 2≤j+1) (by omega) n
    change C (j+1) ≤ evenCount d hd' (j+1) n
    rw [rec]
    exact Nat.le_add_left _ _
  change 1210*A*F j n ≤ 1368*B*F (j+1) n
  have h1 := Nat.mul_le_mul_left (11*A) loss
  have h2 := Nat.mul_le_mul_left 114 small
  have h3 := Nat.mul_le_mul_left (1368*B) fg
  rw [fj]
  nlinarith only [h1,h2,h3]

theorem leading_star {d j S X : Nat} (hd : 12 ≤ d) (hj : 3 ≤ j) (jd : j < d)
    (support : (d-2)*j ≤ 2*S+1) (geo : 20*X ≤ 33*S) :
    let F:=evenCount d (by omega)
    10*10001*(F (j+1) X * F j S) ≤ 19*10000*(F j X * F (j+1) S) := by
  have hd' : 2 ≤ d := by omega
  let F:=evenCount d hd'
  have u := upper hd' (by omega : 2≤j) jd X
  have l := lower hd hj jd support
  change d*(j+1)*F (j+1) X ≤ (d-j)*X*F j X at u
  change 1210*((d-j)*S)*F j S ≤ 1368*(d*(j+1))*F (j+1) S at l
  have supportPos : 0<S := by
    have bound := Nat.mul_le_mul_left (d-2) hj
    omega
  have kpos : 0 < 20*1210*(d*(j+1))*((d-j)*S) := by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) supportPos)
  apply Nat.le_of_mul_le_mul_left (c:=20*1210*(d*(j+1))*((d-j)*S)) _ kpos
  have p := Nat.mul_le_mul u l
  have pp := Nat.mul_le_mul_left (10*10001*20) p
  have gg := Nat.mul_le_mul_right ((d-j)*1368*d*(j+1)*(F j X*F (j+1) S)) geo
  have g := Nat.mul_le_mul_left (10*10001) gg
  change _*(10*10001*(F (j+1) X*F j S)) ≤ _*(19*10000*(F j X*F (j+1) S))
  nlinarith only [pp,g,Nat.zero_le ((d-j)*S*d*(j+1)*F j X*F (j+1) S)]

end Dary.CertStarTilt
