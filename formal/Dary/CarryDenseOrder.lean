import Dary.CarryTP2
import Dary.DenseSeed

namespace Dary.Carry.Dense
open Profile

/-- Comparison of all coefficient minors together with coordinate monotonicity. -/
structure Ordered (l h : ℤ → ℚ) : Prop where
  low : ∀ i, 0≤l i
  mono : ∀ i, l i≤h i
  minors : ∀ i j, j≤i → l i*h j≤l j*h i

theorem Ordered.refl (c : ℤ→ℚ) (hc : ∀ i, 0≤c i) : Ordered c c :=
  ⟨hc,fun _=>le_rfl,fun _ _ _=>le_of_eq (mul_comm _ _)⟩

theorem Ordered.trans {a b c : ℤ→ℚ} (ab : Ordered a b) (bc : Ordered b c) : Ordered a c := by
  refine ⟨ab.low,fun i=>(ab.mono i).trans (bc.mono i),?_⟩
  intro i j ji
  by_cases z : b i=0
  · have ai := le_antisymm ((ab.mono i).trans_eq z) (ab.low i)
    rw [ai,zero_mul]
    exact mul_nonneg (ab.low j) ((bc.low i).trans (bc.mono i))
  · have bp : 0<b i := lt_of_le_of_ne (bc.low i) (Ne.symm z)
    apply le_of_mul_le_mul_right _ bp
    calc
      a i*c j*b i = a i*(b i*c j) := by ring1
      _ ≤ a i*(b j*c i) := mul_le_mul_of_nonneg_left (bc.minors i j ji) (ab.low i)
      _ = (a i*b j)*c i := by ring1
      _ ≤ (a j*b i)*c i := mul_le_mul_of_nonneg_right (ab.minors i j ji) ((bc.low i).trans (bc.mono i))
      _ = a j*c i*b i := by ring1

theorem replace_slot (xs : List (ℚ×ℚ)) (nn : ∀ r∈xs,0≤r.1 ∧ 0≤r.2)
    (l h : ℚ×ℚ) (ln : 0≤l.1 ∧ 0≤l.2) (lh : l.1≤h.1 ∧ l.2≤h.2)
    (tp : l.2*h.1≤l.1*h.2) :
    Ordered (signedMarks (l::xs)) (signedMarks (h::xs)) := by
  have non := signedMarks_nonneg xs nn
  constructor
  · exact signedMarks_nonneg _ (by simpa using And.intro ln nn)
  · intro i
    exact add_le_add (mul_le_mul_of_nonneg_right lh.1 (non _)) (mul_le_mul_of_nonneg_right lh.2 (non _))
  · intro i j ji
    by_cases eq : j=i
    · subst j; rfl
    · have lc := signedMarks_lc xs nn j (i-1) (by omega)
      simp only [sub_add_cancel] at lc
      have v := mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr lc)
      simp only [signedMarks]
      linarith only [v]

theorem sibling_step (d n : ℕ) (hd : 0<d) :
    siblings d n=siblings d (n+1) ∨
    ∃ xs, (siblings d n).Perm (n/d::xs) ∧ (siblings d (n+1)).Perm ((n/d+1)::xs) := by
  rcases step_residue d n hd with ⟨quo,rem,small⟩ | ⟨quo,rem,large⟩
  · right
    refine ⟨List.replicate (d-2-n%d) (n/d) ++ List.replicate (n%d) (n/d+1),?_,?_⟩
    · rw [siblings,show d-1-n%d=(d-2-n%d)+1 by omega,List.replicate_succ]
      rfl
    · rw [siblings,quo,rem,show d-1-(n%d+1)=d-2-n%d by omega,List.replicate_succ]
      exact perm_middle_nat _ _ _
  · left
    simp [siblings,quo,rem,show d-1-n%d=0 by omega,show d-1=n%d by omega]

def sib (F : ℕ→ℕ→ℕ) (p d n : ℕ) :=
  signedMarks ((siblings d n).map (rationalState F p))

theorem sibling_order {d K p s y : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (pk : p+1<K) (sy : s≤y) :
    Ordered (sib (evenCount d (by omega)) p d s) (sib (evenCount d (by omega)) p d y) := by
  let F:=evenCount d (show 2≤d by omega)
  let state:=rationalState F p
  have nn (a : List ℕ) : ∀ r∈a.map state,0≤r.1 ∧ 0≤r.2 := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  induction y,sy using Nat.le_induction with
  | base => exact Ordered.refl _ (signedMarks_nonneg _ (nn _))
  | succ n _ ih =>
    apply (ih nn).trans
    rcases sibling_step d n (by omega) with e | ⟨xs,ha,hb⟩
    · unfold sib
      rw [e]
      exact Ordered.refl _ (signedMarks_nonneg _ (nn _))
    · let q:=n/d
      have left : sib F p d n = signedMarks (state q::xs.map state) :=
        funext fun i=>signedMarks_perm (ha.map state) i
      have right : sib F p d (n+1) = signedMarks (state (q+1)::xs.map state) :=
        funext fun i=>signedMarks_perm (hb.map state) i
      change Ordered (sib F p d n) (sib F p d (n+1))
      rw [left,right]
      apply replace_slot _ (nn _) _ _ ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
      · dsimp [state,rationalState]
        exact ⟨by exact_mod_cast evenCount_mono_step (show 2≤d by omega) q p,
          by exact_mod_cast evenCount_mono_step (show 2≤d by omega) q (p+1)⟩
      · dsimp [state,rationalState]
        exact_mod_cast TP.all_weak hd prior p pk q
end Dary.Carry.Dense
