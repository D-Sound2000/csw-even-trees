import Dary.RootGrowthScale
import Dary.CarryTP2

namespace Dary.Root.Scale
open Profile

def perturb (d : Nat) : Nat → Nat → ℚ
  | 0, _ => 1
  | h+1, i => (1+error d i)*perturb d h (i/d)

def digit (d i : Nat) : ℚ := ((d-i%d:Nat):ℚ)/((i%d+1:Nat):ℚ)

def digitProduct (d : Nat) : Nat → Nat → ℚ
  | 0, _ => 1
  | h+1, i => digit d i*digitProduct d h (i/d)

theorem perturb_one_le (d h i : Nat) : 1≤perturb d h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    change 1≤(1+error d i)*perturb d h (i/d)
    exact one_le_mul_of_one_le_of_one_le (by have := error_nonneg d i; linarith) (ih _)

theorem digit_pos {d : Nat} (hd : 0<d) (i : Nat) : 0<digit d i := by
  have h : 0<d-i%d := Nat.sub_pos_of_lt (Nat.mod_lt i hd)
  unfold digit
  exact div_pos (by exact_mod_cast h) (by exact_mod_cast Nat.zero_lt_succ (i%d))

theorem digitProduct_pos {d : Nat} (hd : 0<d) (h i : Nat) : 0<digitProduct d h i := by
  induction h generalizing i with
  | zero => exact zero_lt_one
  | succ h ih => exact mul_pos (digit_pos hd _) (ih _)

theorem source_order {d K j : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (hK : j+1<K) : ordered (evenCount d (by omega)) j := by
  let F := evenCount d (by omega)
  intro a b ab
  by_cases hsmall : a<j
  · rw [evenCount_past d (by omega) (by omega : a<j+1)]
    simp
  · have la : 0<(F j a:ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) j a).mpr (by omega)
    have lb : 0<(F j b:ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) j b).mpr (by omega)
    have h := Carry.TP.ratios_ordered hd prior hK (by omega : j≤a) ab
    exact_mod_cast (div_le_div_iff₀ la lb).mp h

private theorem quotient_rev (d h n : Nat) : n/d/d^h = n/d^(h+1) := by
  rw [Nat.div_div_eq_div_mul,pow_succ']
private theorem ceil_one (n : Nat) : ceilQ 1 n=n := by simp [ceilQ,Nat.mod_one]

theorem quotient_mono {d a b : Nat} (h : a≤b) : a/d≤b/d := Nat.div_le_div_right h

/-- Both endpoints of the per-digit telescope. The digit product is independent
of host size, so it cancels when comparing the two moving branches. -/
theorem width_bounds {d K : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (h p n : Nat) (hlt : p+1<K) (jmin : 1≤p/d^h) (spec : d=3 → 2≤p/d^h)
    (support : p/d^h+1≤n/d^h) :
    let F := evenCount d (by omega)
    let J := p/d^h
    digitProduct d h p*widthRatio F J (n/d^h) ≤ perturb d h p*widthRatio F p n ∧
    widthRatio F p n ≤ perturb d h p*digitProduct d h p*widthRatio F J (ceilQ (d^h) n) := by
  let F := evenCount d (by omega)
  induction h generalizing p n with
  | zero => simp [perturb,digitProduct,ceil_one]
  | succ h ih =>
    let j := p/d
    have jq : j/d^h=p/d^(h+1) := quotient_rev d h p
    have nn := quotient_rev d h n
    have jj : p/d^(h+1)≤j := jq ▸ Nat.div_le_self _ _
    have js : j+1≤n/d := by
      by_contra! fail
      have bad := quotient_mono (d:=d^h) (by omega : n/d≤j)
      omega
    have jr : j≤p := Nat.div_le_self _ _
    have jK : j+1<K := by omega
    have hpos := (show 0<d by omega)
    have idp : d*j+p%d=p := by dsimp [j]; have := Nat.mod_add_div p d; omega
    have raw := digit_step (j:=j) (c:=p%d) hd (by omega) (Nat.mod_lt _ hpos) prior jK
      (fun e=> (spec e).trans jj) (source_order hd prior jK) js
    dsimp only at raw
    rw [idp] at raw
    change digit d p*widthRatio F j (n/d)≤(1+error d p)*widthRatio F p n ∧
      widthRatio F p n≤(1+error d p)*digit d p*widthRatio F j (ceilQ d n) at raw
    have L := ih j (n/d) jK (jq.symm ▸ jmin) (fun e=>jq.symm ▸ spec e) (by omega)
    have up : n/d≤ceilQ d n := Nat.le_add_right _ _
    have hi := quotient_mono (d:=d^h) up
    have R := ih j (ceilQ d n) jK (jq.symm ▸ jmin) (fun e=>jq.symm ▸ spec e) (by omega)
    dsimp only at L R ⊢
    have cp : ceilQ (d^h) (ceilQ d n)=ceilQ (d^(h+1)) n := by
      rw [ceilQ_comp d (d^h) n hpos (Nat.pow_pos hpos),pow_succ']
    rw [jq,nn] at L
    rw [jq,cp] at R
    have dp := (digit_pos hpos p).le
    have er : 0≤1+error d p := by have := error_nonneg d p; linarith
    have pp : 0≤perturb d h j := (zero_le_one.trans (perturb_one_le _ _ _))
    change digit d p*digitProduct d h j*widthRatio F _ _ ≤
      ((1+error d p)*perturb d h j)*widthRatio F p n ∧
      widthRatio F p n ≤ ((1+error d p)*perturb d h j)*(digit d p*digitProduct d h j)*widthRatio F _ _
    constructor
    · have a := mul_le_mul_of_nonneg_left L.1 dp
      have b := mul_le_mul_of_nonneg_left raw.1 pp
      linarith only [a,b]
    · have b := mul_le_mul_of_nonneg_left R.2 (mul_nonneg er dp)
      linarith only [raw.2,b]

theorem growth_ordered {d K p n : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (hlt : p+1<K) (support : p+1≤n) :
    growth (evenCount d (by omega)) p n ≤ growth (evenCount d (by omega)) (p+1) n := by
  let F := evenCount d (by omega)
  have f : (0:ℚ)<F p n := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) p n).mpr (by omega)
  have g : (0:ℚ)<F (p+1) n := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) (p+1) n).mpr support
  rw [growth,growth,div_le_div_iff₀ f g]
  have ord := Carry.TP.all_weak hd prior p hlt n
  exact_mod_cast (Nat.mul_comm _ _).le.trans (ord.trans (Nat.mul_comm _ _).le)

/-- Simultaneous localization for both parent widths. With c=d the crossing
growth is supported entirely on the high child width. -/
theorem growth_bounds {d K : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (h p n : Nat) (hlt : p+1<K) (jmin : 1≤p/d^h) (spec : d=3 → 2≤p/d^h)
    (support : p/d^h+1≤n/d^h) (w : Nat) (hw : w=p ∨ w=p+1) :
    let F := evenCount d (by omega)
    let J := p/d^h
    growth F J (n/d^h) ≤ perturb d h p*growth F w n ∧
    growth F w n ≤ perturb d h p*growth F (J+1) (n/d^h) := by
  let F := evenCount d (by omega)
  induction h generalizing p n w with
  | zero =>
    simp only [pow_zero,Nat.div_one,perturb,one_mul] at support ⊢
    have order := growth_ordered hd prior hlt support
    rcases hw with rfl|rfl
    · exact ⟨le_rfl,order⟩
    · exact ⟨order,le_rfl⟩
  | succ h ih =>
    let j := p/d
    have jq : j/d^h=p/d^(h+1) := quotient_rev d h p
    have nn := quotient_rev d h n
    have jj : p/d^(h+1)≤j := jq ▸ Nat.div_le_self _ _
    have js : j+1≤n/d := by
      by_contra! fail
      have bad := quotient_mono (d:=d^h) (by omega : n/d≤j)
      omega
    have jr : j≤p := Nat.div_le_self _ _
    have jK : j+1<K := by omega
    obtain ⟨c,hc,idw⟩ : ∃ c, c≤d ∧ w=d*j+c := by
      have eq := Nat.mod_add_div p d
      have lt := Nat.mod_lt p (show 0<d by omega)
      rcases hw with e|e <;> rw [e]
      · exact ⟨p%d,by omega,by dsimp [j]; omega⟩
      · exact ⟨p%d+1,by omega,by dsimp [j]; omega⟩
    have step := growth_step (j:=j) (c:=c) hd (by omega) hc prior jK
      (fun e=> (spec e).trans jj) (source_order hd prior jK) js
    dsimp only at step
    rw [←idw] at step
    have smaller := error_mono (by omega : 0<d) (show p≤w by omega)
    have ge (a b : Nat) : 0≤growth F a b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have lower := step.1.trans (mul_le_mul_of_nonneg_right (add_le_add_left smaller 1) (ge w n))
    have upper := step.2.trans (mul_le_mul_of_nonneg_right (add_le_add_left smaller 1) (ge (j+1) (n/d)))
    have L := ih j (n/d) jK (jq.symm ▸ jmin) (fun e=>jq.symm ▸ spec e) (by omega) j (Or.inl rfl)
    have R := ih j (n/d) jK (jq.symm ▸ jmin) (fun e=>jq.symm ▸ spec e) (by omega) (j+1) (Or.inr rfl)
    dsimp only at L R ⊢
    rw [jq,nn] at L R
    have er : 0≤1+error d p := by have := error_nonneg d p; linarith
    have pp : 0≤perturb d h j := zero_le_one.trans (perturb_one_le _ _ _)
    change growth F _ _≤((1+error d p)*perturb d h j)*growth F w n ∧
      growth F w n≤((1+error d p)*perturb d h j)*growth F _ _
    constructor
    · have a := mul_le_mul_of_nonneg_left lower pp
      linarith only [L.1,a]
    · have b := mul_le_mul_of_nonneg_left R.2 er
      linarith only [upper,b]

end Dary.Root.Scale
