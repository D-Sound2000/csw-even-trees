import Dary.RootScale

namespace Dary.Root.Scale
open Profile Loss

def growth (F : Nat → Nat → Nat) (j n : Nat) : ℚ := (F j (n+1):ℚ)/(F j n:ℚ)

/-- Growing a single least capacity in the even vector acts on a crossing
coefficient by a positive linear combination of the two column increments. -/
theorem cross_growth (d n j c : Nat) (hd : 0<d) (F : Nat → Nat → Nat)
    (tp : ordered F j) :
    F j (n/d+1)*cross F d j c n ≤ F j (n/d)*cross F d j c (n+1) ∧
    F (j+1) (n/d)*cross F d j c (n+1) ≤ F (j+1) (n/d+1)*cross F d j c n := by
  let row := Carry.columnState F j
  let xs := (Carry.siblings d n).map row
  have ea : cross F d j c n=marks (row (n/d)::xs) c := by
    unfold cross
    rw [Carry.capacities_split d n hd]
    rfl
  have eb : cross F d j c (n+1)=marks (row (n/d+1)::xs) c := by
    exact marks_perm ((Carry.capacities_next_split d n hd).map row) c
  have ord := tp (n/d) (n/d+1) (by omega)
  rw [ea,eb]
  cases c with
  | zero =>
    simp only [marks_cons_zero,row,Carry.columnState]
    constructor
    · exact le_of_eq (by ring1)
    · calc
        _ = (F (j+1) (n/d)*F j (n/d+1))*marks xs 0 := by ring1
        _ ≤ _ := (Nat.mul_le_mul_right _ ord).trans (le_of_eq (by ring1))
  | succ c =>
    simp only [marks_cons_succ,row,Carry.columnState]
    have a := Nat.mul_le_mul_right (marks xs c) ord
    have b := Nat.mul_le_mul_right (marks xs (c+1)) ord
    constructor <;> nlinarith only [a,b]

/-- The two adjacent parent widths use the same child pair even at the
all-upper digit. Keeping c=d avoids changing the lower pair at a carry. -/
theorem growth_step {d K j c n : Nat} (hd : 3≤d) (hj : 1≤j) (hc : c≤d)
    (prior : EarlierColumns d (by omega) K) (hlt : j+1<K) (special : d=3 → 2≤j)
    (tp : ordered (evenCount d (by omega)) j) (support : j+1≤n/d) :
    let F := evenCount d (by omega)
    let i := d*j+c
    growth F j (n/d) ≤ (1+error d i)*growth F i n ∧
    growth F i n ≤ (1+error d i)*growth F (j+1) (n/d) := by
  let F := evenCount d (by omega)
  let i := d*j+c
  let A : ℚ := cross F d j c n
  let B : ℚ := cross F d j c (n+1)
  let E := 1+error d i
  have rate := cross_growth d n j c (by omega) F tp
  have ap : 0<A := by dsimp only [A,F]; exact_mod_cast cross_positive (by omega : 2≤d) hc support
  have bn : 0≤B := Nat.cast_nonneg _
  have ln : 0<(F j (n/d):ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) j (n/d)).mpr (by omega)
  have hn : 0<(F (j+1) (n/d):ℚ) := by exact_mod_cast (Carry.evenCount_positive_iff (by omega : 2≤d) (j+1) (n/d)).mpr support
  have el : 0≤E := by have := error_nonneg d i; dsimp [E]; linarith
  have old := full_range hd hj hc prior hlt special n
  have new := full_range hd hj hc prior hlt special (n+1)
  change A≤(F i n:ℚ) ∧ (F i n:ℚ)≤E*A at old
  change B≤(F i (n+1):ℚ) ∧ (F i (n+1):ℚ)≤E*B at new
  have pos := ap.trans_le old.1
  have lo : growth F j (n/d) ≤ B/A := by
    rw [growth,div_le_div_iff₀ ln ap]
    dsimp only [A,B]
    exact_mod_cast rate.1.trans (le_of_eq (Nat.mul_comm _ _))
  have hi : B/A ≤ growth F (j+1) (n/d) := by
    rw [growth,div_le_div_iff₀ ap hn]
    dsimp only [A,B]
    exact_mod_cast (Nat.mul_comm _ _).le.trans rate.2
  change growth F j (n/d)≤E*growth F i n ∧ growth F i n≤E*growth F (j+1) (n/d)
  constructor
  · apply lo.trans
    rw [growth,←mul_div_assoc,div_le_div_iff₀ ap pos]
    have z := mul_le_mul_of_nonneg_left old.2 bn
    have v := mul_le_mul_of_nonneg_right new.1 (mul_nonneg el ap.le)
    linarith only [z,v]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hi el)
    rw [growth,←mul_div_assoc,div_le_div_iff₀ pos ap]
    have z := mul_le_mul_of_nonneg_right new.2 ap.le
    have v := mul_le_mul_of_nonneg_left old.1 (mul_nonneg el bn)
    linarith only [z,v]

end Dary.Root.Scale
