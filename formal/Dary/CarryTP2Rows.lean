import Dary.CarryTP2Marginal
import Dary.CarryData
import Dary.CarrySupport
import Dary.CertTP2Outside

namespace Dary.Carry.TP
open Dary.Profile Dary.Root.Factorial

def fixedRows (d : ℕ) (hd : 2≤d) (p n : ℕ) : List Row :=
  (siblings d n).map (columnState (evenCount d hd) p)

def crossCount (d : ℕ) (hd : 2≤d) (p b n t : ℕ) :=
  marks (columnState (evenCount d hd) p t::fixedRows d hd p n) b

def withinCount (d : ℕ) (hd : 2≤d) (k n t : ℕ) :=
  evenCount d hd k t + ((siblings d n).map (evenCount d hd k)).sum

theorem two_root_scores {d : ℕ} (hd : 2≤d) (p c n : ℕ) (hc : c≤d) (hk : 2≤d*p+c) :
    let k:=d*p+c
    let q:=n/d
    evenCount d hd k n=withinCount d hd k n q+crossCount d hd p c n q ∧
    evenCount d hd k (n+1)=withinCount d hd k n (q+1)+crossCount d hd p c n (q+1) := by
  dsimp only
  rw [evenCount_digits hd p c n hc hk,evenCount_digits hd p c (n+1) hc hk,
    capacities_split d n (by omega),score_perm _ _ _ _ (capacities_next_split d n (by omega))]
  constructor <;> rfl

theorem within_zero {d : ℕ} (hd : 2≤d) (k n t : ℕ) (ht : t<k) (hq : n/d+1<k) :
    withinCount d hd k n t=0 := by
  unfold withinCount
  rw [evenCount_past d hd ht,zero_add]
  apply map_sum_is_zero
  intro s hs
  apply evenCount_past
  rcases List.mem_append.mp hs with h|h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    omega
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact hq

theorem crossing_weak (x y : Row) (rows : List Row) (j : ℕ) (xy : x.2*y.1≤x.1*y.2) :
    marks (x::rows) (j+1)*marks (y::rows) j ≤ marks (x::rows) j*marks (y::rows) (j+1) := by
  have lc := coeff_lc rows (j:ℤ) (j:ℤ) le_rfl
  have hxy : (0:ℚ)≤(x.1:ℚ)*y.2-x.2*y.1 := sub_nonneg.mpr (by exact_mod_cast xy)
  have h := mul_nonneg hxy (sub_nonneg.mpr lc)
  have Z : coeff (x::rows) (j+1:ℕ)*coeff (y::rows) j ≤
      coeff (x::rows) j*coeff (y::rows) (j+1:ℕ) := by
    simp only [Nat.cast_succ,coeff_cons,add_sub_cancel_right]
    linarith only [h]
  simp only [coeff_nat] at Z
  exact_mod_cast Z

def rate (F : ℕ→ℕ→ℕ) (i n : ℕ) : ℚ := (F i (n+1):ℚ)/F i n

def gap (F : ℕ→ℕ→ℕ) (i n : ℕ) : ℚ := (n:ℚ)*(rate F (i+1) n-rate F i n)

theorem predicate_iff {d : ℕ} (hd : 2≤d) (j n : ℕ) (hjn : j+1≤n) :
    SparseTP.predicate d j n ↔
      (if n<d*j-1 then 0 else (1:ℚ)/(2^j)) ≤ gap (evenCount d hd) j n := by
  let F:=evenCount d hd
  have hn : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have f : (0:ℚ)<F j n := by exact_mod_cast (evenCount_positive_iff hd j n).2 (by omega)
  have g : (0:ℚ)<F (j+1) n := by exact_mod_cast (evenCount_positive_iff hd (j+1) n).2 hjn
  unfold SparseTP.predicate
  rw [dif_pos hd]
  dsimp only
  by_cases cut : n<d*j-1
  · simp only [if_pos cut,gap,rate]
    rw [mul_nonneg_iff_of_pos_left hn,sub_nonneg,div_le_div_iff₀ f g]
    norm_cast
    simp only [F,mul_comm]
  · simp only [if_neg cut,gap,rate]
    have den : (0:ℚ)<(F j n * F (j+1) n:ℚ) := mul_pos f g
    have po : (0:ℚ)<2^j := pow_pos (by norm_num) j
    have m : (F (j+1) (n+1):ℚ)/F (j+1) n-F j (n+1)/F j n =
        ((F j n:ℚ)*F (j+1) (n+1)-F (j+1) n*F j (n+1))/(F j n*F (j+1) n) := by
      field_simp [f.ne',g.ne']
      ring1
    change _ ↔ _ ≤ (n:ℚ)*((F (j+1) (n+1):ℚ)/F (j+1) n - F j (n+1)/F j n)
    rw [m,←mul_div_assoc,div_le_div_iff₀ po den]
    constructor
    · intro x
      have h : (F j n:ℚ)*F (j+1) n + (2:ℚ)^j*n*(F (j+1) n*F j (n+1)) ≤
          (2:ℚ)^j*n*(F j n*F (j+1) (n+1)) := by exact_mod_cast x
      linarith only [h]
    · intro x
      have h : (F j n:ℚ)*F (j+1) n + (2:ℚ)^j*n*(F (j+1) n*F j (n+1)) ≤
          (2:ℚ)^j*n*(F j n*F (j+1) (n+1)) := by linarith only [x]
      exact_mod_cast h

theorem weak_of_predicate {d : ℕ} (hd : 2≤d) (j n : ℕ) (h : SparseTP.predicate d j n) :
    evenCount d hd (j+1) n * evenCount d hd j (n+1) ≤
      evenCount d hd j n * evenCount d hd (j+1) (n+1) := by
  unfold SparseTP.predicate at h
  rw [dif_pos hd] at h
  dsimp only at h
  split at h
  · exact h
  · rename_i hn
    by_cases zero : n=0
    · subst n; rw [evenCount_past d hd (show 0<j+1 by omega),zero_mul]; omega
    have pos : 0<2^j*n := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    apply Nat.le_of_mul_le_mul_left _ pos
    omega

/-- A child too small for a within copy reduces the entire comparison to
the two-by-two crossing identity, even on the lower support boundary q=p. -/
theorem no_within {d j n : ℕ} (hd : 3≤d) (hj : 2≤j) (hn : j+1≤n) (small : n/d+1<j)
    (prior : ∀ i,0<i → i<j → ∀ q, i+1≤q → SparseTP.predicate d i q) :
    SparseTP.predicate d j n := by
  have hd₂ : 2≤d := by omega
  let F:=evenCount d hd₂
  let p:=j/d
  let b:=j%d
  let q:=n/d
  have r := Nat.mod_lt n (by omega : 0<d)
  have br := Nat.mod_lt j (by omega : 0<d)
  have div := Nat.mod_add_div n d
  have je : d*p+b=j := by have := Nat.mod_add_div j d; dsimp [p,b]; omega
  have sub : p<j := Nat.div_lt_self (by omega) (by omega)
  have cut : n<d*j-1 := by
    have ne : q+2≤j := by dsimp [q]; omega
    have M := Nat.mul_le_mul_left d ne
    rw [Nat.mul_add] at M
    dsimp [q] at M
    omega
  have row : F (p+1) q*F p (q+1) ≤ F p q*F (p+1) (q+1) := by
    by_cases zp : p=0
    · rw [zp]; simp [F]
    by_cases inside : p+1≤q
    · exact weak_of_predicate hd₂ p q (prior p (Nat.pos_of_ne_zero zp) sub q inside)
    · rw [show F (p+1) q=0 from evenCount_past d hd₂ (Nat.lt_of_not_ge inside),zero_mul]; exact Nat.zero_le _
  have form (c : ℕ) (hc : c≤d) (hw : j≤d*p+c) :
      F (d*p+c) n=crossCount d hd₂ p c n q ∧ F (d*p+c) (n+1)=crossCount d hd₂ p c n (q+1) := by
    have h := two_root_scores hd₂ p c n hc (by omega)
    dsimp only at h
    have bound : n/d+1<d*p+c := small.trans_le hw
    rw [within_zero hd₂ _ n (n/d) (by omega) bound,within_zero hd₂ _ n (n/d+1) bound bound,zero_add,zero_add] at h
    exact h
  have a := form b (by dsimp [b]; omega) je.ge
  have b₁ : d*p+(b+1)=j+1 := by omega
  have c := form (b+1) (by dsimp [b]; omega) (by omega)
  rw [je] at a
  rw [b₁] at c
  have cc := crossing_weak (columnState F p q) (columnState F p (q+1)) (fixedRows d hd₂ p n) b row
  unfold SparseTP.predicate
  rw [dif_pos hd₂]
  dsimp only
  rw [if_pos cut]
  change F (j+1) n* F j (n+1) ≤ F j n * F (j+1) (n+1)
  rw [a.1,a.2,c.1,c.2]
  exact cc

end Dary.Carry.TP
