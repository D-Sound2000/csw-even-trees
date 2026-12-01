import Dary.LeafCherry
import Dary.RootFar

namespace Dary.Root.Cherry
open Dary.Profile Dary.Carry DirectLow

/-- Twice the gain per unit of the gap, for one distinguished pair of slots. -/
def gainRow (s v : Nat) : Quad := ⟨2,s+v-1,s*v⟩

private theorem pair_identity (s v : Nat) (hs : 0<s) (hsv : s≤v) :
    let o := quadratic (row s) (row (v+1))
    let n := quadratic (row (s+1)) (row v)
    let K := gainRow s v
    (2*n.c0 = 2*o.c0+(v-s)*K.c0) ∧
    (2*n.c1 = 2*o.c1+(v-s)*K.c1) ∧
    (2*n.c2 = 2*o.c2+(v-s)*K.c2) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hsv
  cases s with
  | zero => omega
  | succ u =>
    let s := u+1
    let v := s+l
    have sc := choose_secant s
    have vc := choose_secant v
    have scv := congrArg (·*v) sc
    have vcs := congrArg (·*s) vc
    have hv : (v+1).choose 2 = v+v.choose 2 := by simp [Nat.choose_succ_succ]
    have hs' : (s+1).choose 2 = s+s.choose 2 := by simp [Nat.choose_succ_succ]
    change 2*((s+1)*v) = 2*(s*(v+1))+(v-s)*2 ∧
      2*((s+1)*v.choose 2+(s+1).choose 2*v) =
        2*(s*(v+1).choose 2+s.choose 2*(v+1))+(v-s)*(s+v-1) ∧
      2*((s+1).choose 2*v.choose 2) = 2*(s.choose 2*(v+1).choose 2)+(v-s)*(s*v)
    rw [hv,hs',show v-s=l by dsimp [v]; omega,show s+v-1=u+v by dsimp [s]; omega]
    dsimp only [s,v] at *
    constructor
    · ring1
    constructor
    · nlinarith only [sc,vc]
    · nlinarith only [scv,vcs]

private theorem pair_old (s v : Nat) (hs : 0<s) :
    let o := quadratic (row s) (row (v+1))
    let K := gainRow s v
    2*o.c0 ≤ s*(v+1)*K.c0 ∧ 2*o.c1 ≤ s*(v+1)*K.c1 ∧ 2*o.c2 ≤ s*(v+1)*K.c2 := by
  cases s with
  | zero => omega
  | succ u =>
    let s := u+1
    have sv := choose_secant s
    have vv := choose_secant (v+1)
    have e0 := congrArg (·*(v+1)) sv
    have e1 := congrArg (s*·) vv
    have e2 := congrArg (·*(v+1).choose 2) sv
    have e3 := congrArg (·*(s*s)) vv
    have e4 := congrArg (·*(s.choose 2)) vv
    have hl : s.choose 2 ≤ s*s := by omega
    have hb : 2 * (v+1).choose 2 = v*(v+1) := by nlinarith only [vv]
    have hc := Nat.mul_le_mul_left (v*(v+1)) hl
    dsimp only [quadratic,row,gainRow]
    change 2*(s*(v+1)) ≤ s*(v+1)*2 ∧ _ ∧ _
    change _ ∧ 2*(s*(v+1).choose 2+s.choose 2*(v+1)) ≤ s*(v+1)*(s+v-1) ∧
      2*(s.choose 2*(v+1).choose 2) ≤ s*(v+1)*(s*v)
    rw [show s+v-1=u+v by dsimp [s]; omega]
    dsimp only [s] at *
    constructor
    · omega
    constructor
    · nlinarith only [e0,e1]
    · nlinarith only [congrArg (s.choose 2 * ·) hb,hc]

private theorem marks_identity (s v : Nat) (hs : 0<s) (hsv : s≤v) (mid : List (Nat×Nat)) (r : Nat) :
    2*marks (row (s+1)::row v::mid) r = 2*marks (row s::row (v+1)::mid) r +
      (v-s)*gain (gainRow s v) (marks mid) r := by
  rw [two_factor_expansion,two_factor_expansion]
  have h := pair_identity s v hs hsv
  rcases r with _ | (_ | r) <;> simp only [gain,Nat.mul_add,← Nat.mul_assoc,h.1,h.2.1,h.2.2,
    Nat.add_mul] <;> ring1

private theorem marks_old (s v : Nat) (hs : 0<s) (mid : List (Nat×Nat)) (r : Nat) :
    2*marks (row s::row (v+1)::mid) r ≤ s*(v+1)*gain (gainRow s v) (marks mid) r := by
  have h := pair_old s v hs
  simp only [Nat.mul_add] at h
  rw [two_factor_expansion]
  rcases r with _ | (_ | r) <;> simp only [gain,Nat.mul_add,← Nat.mul_assoc]
  · exact Nat.mul_le_mul_right _ h.1
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (Nat.mul_le_mul_right _ h.2.1)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
      (Nat.mul_le_mul_right _ h.2.1)) (Nat.mul_le_mul_right _ h.2.2)

private theorem near_weight {d s v : Nat} (hd : 3≤d) (hs : 0<s) (hsv : s<v)
    (near : (d-1)*(v-s)<v+1) (tail : List (Nat×Nat)) (r : Nat) :
    2*marks (delta (v/d)::delta (v/d)::tail) r ≤ gain (gainRow s v) (marks tail) r := by
  let p := v/d
  have hp : 3*p ≤ v := (Nat.mul_le_mul_right p hd).trans (Nat.mul_div_le v d)
  have hnear : 2*(v-s) < v+1 := (Nat.mul_le_mul_right (v-s) (show 2≤d-1 by omega)).trans_lt near
  have h0 : 4*p ≤ s+v-1 := by omega
  have h1 : 2*p*p ≤ s*v := by
    calc
      2*p*p = p*(2*p) := by ring1
      _ ≤ s*v := Nat.mul_le_mul (by omega) (by omega)
  change 2*marks (delta p::delta p::tail) r ≤ _
  rw [two_factor_expansion]
  rcases r with _ | (_ | r)
  · simp [gain,quadratic,delta,gainRow]
  · have h0' := Nat.mul_le_mul_right (marks tail 0) h0
    simp only [gain,quadratic,delta,gainRow,one_mul,mul_one,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc] at *
    omega
  · have h0' := Nat.mul_le_mul_right (marks tail (r+1)) h0
    have h1' := Nat.mul_le_mul_right (marks tail r) h1
    simp only [gain,quadratic,delta,gainRow,one_mul,mul_one,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc] at *
    omega

private theorem repeat_lower {s : Nat} {xs : List Nat} (hm : ∀ a ∈ xs, s≤a) :
    List.Forall₂ (fun x y : Nat×Nat => x.1≤y.1 ∧ x.2≤y.2)
      (List.replicate xs.length (row s)) (xs.map row) := by
  induction xs with
  | nil => exact .nil
  | cons a t ih =>
    have hsa := hm a (by simp)
    have hch : s.choose 2 ≤ a.choose 2 := by
      rw [← evenCount_pair (d:=2) (by decide), ← evenCount_pair (d:=2) (by decide)]
      exact evenCount_mono _ _ hsa
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    exact .cons (show (row s).1≤(row a).1 ∧ (row s).2≤(row a).2 from ⟨hsa,hch⟩)
      (ih (fun t ht => hm t (by simp [ht])))

private theorem doubled_telescope {U : Nat→Nat} {s v K : Nat} (h : s≤v)
    (hb : ∀ n, s≤n → n<v → 2*U (n+1) ≤ 2*U n+K) :
    2*U v ≤ 2*U s + (v-s)*K := Star.telescoping_ceiling (U := fun n => 2*U n) h hb

private theorem near_payment {d k s v : Nat} (hd : 3≤d) (hlo : d≤k) (hhi : k≤2*d)
    (hs : 0<s) (hsv : s<v) (near : (d-1)*(v-s)<v+1)
    (mid : List Nat) (hl : mid.length+2=d) (hm : ∀ t ∈ mid, s≤t) :
    let U := increment (evenCount d (show 2≤d by omega)) k
    U v + marks (row s::row (v+1)::mid.map row) (k-d) ≤
      U s + marks (row (s+1)::row v::mid.map row) (k-d) := by
  let U := increment (evenCount d (show 2≤d by omega)) k
  let r := k-d
  let K := gain (gainRow s v) (marks (mid.map row)) r
  have hv2 : 2*(v-s) < v+1 := (Nat.mul_le_mul_right (v-s) (show 2≤d-1 by omega)).trans_lt near
  have hvs : v≤d*s := by
    have h2 := Nat.mul_le_mul_right s (show 2≤d by omega)
    omega
  have hh := repeat_lower hm
  rw [show mid.length=d-2 by omega] at hh
  have coef : marks (delta (v/d)::delta (v/d)::List.replicate (d-2) (row s)) r ≤
      marks (delta (v/d)::delta (v/d)::mid.map row) r :=
    marks_monotone (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ hh)) _
  have bound : 2 * marks (delta (v/d)::delta (v/d)::List.replicate (d-2) (row s)) r ≤ K :=
    (Nat.mul_le_mul_left 2 coef).trans (near_weight hd hs hsv near _ _)
  have tel := doubled_telescope (U:=U) (K:=K) hsv.le (fun n _ hnv => by
    have cur := curvature hd hlo hhi n s (v/d) (by omega)
      (Nat.div_le_div_right (show n+1≤v by omega))
    change U (n+1) ≤ U n + marks _ r at cur
    omega)
  have hi := marks_identity s v hs hsv.le (mid.map row) r
  change U v+_ ≤ U s+_
  change 2*_ = 2*_+(v-s)*K at hi
  dsimp only [r] at hi
  omega

private theorem tail_sum {d k : Nat} (hd : 2≤d) (hk : 0<k) (xs : List Nat) :
    (xs.map (evenCount d hd k)).sum ≤ evenCount d hd k xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact (Nat.add_le_add_left ih _).trans (evenCount_superadd hd hk _ _)

private theorem min_sum {s : Nat} {xs : List Nat} (h : ∀ t ∈ xs, s≤t) : xs.length*s ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hmin := h a (by simp)
    have hsum := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

private theorem far_payment {d k s v : Nat} (hd : 3≤d) (hlo : d≤k)
    (hs : 0<s) (hsv : s<v) (far : v+1≤(d-1)*(v-s))
    (mid : List Nat) (hl : mid.length+2=d) (hm : ∀ t ∈ mid, s≤t)
    (lose : let U := increment (evenCount d (show 2≤d by omega)) k
      U s + marks (row (s+1)::row v::mid.map row) (k-d) <
      U v + marks (row s::row (v+1)::mid.map row) (k-d)) :
    let F := evenCount d (show 2≤d by omega) k
    ((s::(v+1)::mid).map F).sum + marks (row s::row (v+1)::mid.map row) (k-d) ≤
      F (s::(v+1)::mid).sum := by
  let hd2 : 2≤d := by omega
  let F := evenCount d hd2 k
  let U := increment (evenCount d hd2) k
  let P := marks (row s::row (v+1)::mid.map row) (k-d)
  let P' := marks (row (s+1)::row v::mid.map row) (k-d)
  let K := gain (gainRow s v) (marks (mid.map row)) (k-d)
  let y := s+mid.sum
  let z := v-s
  have gain : 2*P'=2*P+z*K := marks_identity s v hs hsv.le _ _
  change U s+P' < U v+P at lose
  have hum := evenCount_increment_mono_step hd2 v k
  change U v≤U (v+1) at hum
  have bl : z*K ≤ 2*U (v+1) := by omega
  have old : 2*P ≤ s*(v+1)*K := marks_old s v hs _ _
  have hlower := min_sum hm
  have hmin : (d-1)*s≤y := by
    rw [show d-1=mid.length+1 by omega,Nat.succ_mul]
    dsimp [y]; omega
  have eq : P ≤ y*U (v+1) := by
    apply Nat.le_of_mul_le_mul_left (a:=P) (b:=y*U (v+1)) (c:=2*z) _ (by dsimp [z]; omega)
    calc
      2*z*P = z*(2*P) := by ring1
      _ ≤ z*(s*(v+1)*K) := Nat.mul_le_mul_left _ old
      _ = s*(v+1)*(z*K) := by ring1
      _ ≤ s*(v+1)*(2*U (v+1)) := Nat.mul_le_mul_left _ bl
      _ ≤ s*((d-1)*z)*(2*U (v+1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ far)
      _ = (2*z)*(((d-1)*s)*U (v+1)) := by ring1
      _ ≤ (2*z)*(y*U (v+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmin)
  have htail := tail_sum hd2 (show 0<k by omega) (s::mid)
  change F s+(mid.map F).sum ≤ F y at htail
  have hpay := evenCount_payment hd (show 2≤k by omega) (v+1) y
  change F (v+1)+F y+y*U (v+1) ≤ F ((v+1)+y) at hpay
  change F s+(F (v+1)+(mid.map F).sum)+P ≤ F (s+((v+1)+mid.sum))
  rw [show s+((v+1)+mid.sum)=(v+1)+y by dsimp [y]; omega]
  omega

theorem numeric_cherry {d k : Nat} (hd : 3≤d) (hlo : d≤k) (hhi : k≤2*d) :
    NumericAt d (show 2≤d by omega) k := by
  let hd2 : 2≤d := by omega
  apply numeric_at_of_extreme_step hd2 (by omega)
  intro s x mid hl gap hm _ _
  by_cases hz : s=0
  · subst s
    exact Or.inl (FarRoot.vacant_dominated hd2 (by omega) _ (Nat.div_pos hlo (by omega)))
  have hs : 0<s := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤x by omega)
  have hsv : s<v := by omega
  have hmin : ∀ t ∈ mid, s≤t := fun t h => (hm t h).1
  let F := evenCount d hd2 k
  let U := increment (evenCount d hd2) k
  let P := marks (row s::row (v+1)::mid.map row) (k-d)
  let P' := marks (row (s+1)::row v::mid.map row) (k-d)
  have form : ∀ n,F (n+1)=F n+U n := fun _ => (telescoped_increment _ _ _).symm
  by_cases transfer : U v+P ≤ U s+P'
  · right
    rw [scores hd2 hlo hhi (by simpa using hl),scores hd2 hlo hhi (by simpa using hl)]
    change F s + (F (v+1) + (mid.map F).sum) + P ≤
      F (s+1) + (F v + (mid.map F).sum) + P'
    rw [form v,form s]
    omega
  · left
    have far : v+1 ≤ (d-1)*(v-s) := by
      apply Nat.le_of_not_gt
      intro hn
      exact transfer (near_payment hd hlo hhi hs hsv hn mid hl hmin)
    rw [scores hd2 hlo hhi (by simpa using hl)]
    exact far_payment hd hlo hs hsv far mid hl hmin (Nat.lt_of_not_ge transfer)

/-- Finite extremality on all genuine d-ary hosts for every width at most 2d. -/
theorem finite_cherry_extremality {d k : Nat} (hd : 3≤d) (hk : 0<k) (hkd : k≤2*d) :
    ColumnExtremality d (show 2≤d by omega) (evenTree d k (by omega) hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases star : k≤d
    · exact Star.finite_star_extremality (by omega) hk star
    apply column_of_evenJoins (by omega) hk
    · intro j hj hjk
      exact ih _ hjk hj (by omega)
    · exact evenJoins_of_numericAt (by omega) (by omega) (numeric_cherry hd (by omega) hkd)

end Dary.Root.Cherry
