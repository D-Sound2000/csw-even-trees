import Dary.CarryDenseLift
import Dary.LeafTripleMoments
import Dary.RootThree
namespace Dary.Carry.Dense
open Profile Root Root.Triple

def pairCount (n : ℚ) := n*(n-1)/2
def tripleCount (n r : ℚ) := n*(n-1)*(n-2)/6-r*(n-2)

theorem pair_eq {d : ℕ} (hd : 2≤d) (n : ℕ) : (evenCount d hd 2 n:ℚ)=pairCount n := by
  rw [evenCount_pair hd]
  dsimp [pairCount]
  linarith only [cast_choose_pair n]

theorem cast_choose_triple (n : ℕ) : (n.choose 3:ℚ)=tripleCount n 0 := by
  induction n with
  | zero => norm_num [tripleCount]
  | succ n ih =>
    rw [show (n+1).choose 3=n.choose 2+n.choose 3 from Nat.choose_succ_succ n 2]
    dsimp [tripleCount] at ih ⊢
    push_cast
    linarith only [ih,cast_choose_pair n]

theorem triple_low {d : ℕ} (hd : 3≤d) (n : ℕ) (nd : n≤d) :
    (evenCount d (by omega) 3 n:ℚ)=tripleCount n 0 := by
  by_cases small : n<3
  · rw [evenCount_past _ _ small,←cast_choose_triple,Nat.choose_eq_zero_of_lt small]
  · rw [evenCount_star (show 2≤d by omega) (by decide) (by omega) nd,cast_choose_triple]

theorem triple_high {d : ℕ} (hd : 3≤d) (n : ℕ) (dn : d≤n) (n2 : n≤2*d) :
    (evenCount d (by omega) 3 n:ℚ)=tripleCount n ((n:ℚ)-d) := by
  let r:=n-d
  have rn : n=d*1+r := by dsimp [r]; omega
  have hr : r≤d := by dsimp [r]; omega
  let xs:=capacities d n
  let F:=evenCount d (show 2≤d by omega)
  have hcase : F 3 n=Star.objective (F 3) 3 xs :=
    (evenCount_score (show 2≤d by omega) (show 2≤3 by decide) n).trans
      (Star.score_star (show 2≤d by omega) (by decide) hd (capacities_length d n (by omega)))
  have caps : xs=List.replicate (d-r) 1 ++List.replicate r 2 := by
    change capacities d n=_
    conv_lhs => rw [rn]
    exact capacities_digits (by omega) 1 r hr
  have no := map_sum_is_zero (xs:=xs) (f:=F 3) (by
    intro z hz
    rw [caps] at hz
    rcases List.mem_append.mp hz with e|e <;> obtain ⟨_,rfl⟩ := List.mem_replicate.mp e <;>
      exact evenCount_past _ _ (by decide))
  have hh : F 3 n=Star.elem 3 xs := by simpa only [Star.objective,no,zero_add] using hcase
  have mom := (balanced_moment_eqs d r 1 hr).2
  simp only [Nat.cast_one,one_pow,mul_one] at mom
  rw [←caps] at mom
  have rcast : (r:ℚ)=(n:ℚ)-d := by dsimp [r]; exact Nat.cast_sub dn
  change (F 3 n:ℚ)=_
  rw [hh]
  dsimp [tripleCount]
  rw [rcast] at mom
  linarith only [mom]

/-- Both scalar endpoint exchanges, including zero supports of either row. -/
theorem scalar_exchanges {d K j s y : ℕ} (hd : 3≤d) (prior : Root.EarlierColumns d (by omega) K)
    (hj : 0<j) (hK : j+1<K) (sy : s≤y) :
    let F:=evenCount d (show 2≤d by omega)
    F j s*F j (y+1)≤F j (s+1)*F j y ∧
    F (j+1) s*F (j+1) (y+1)≤F (j+1) (s+1)*F (j+1) y := by
  let F:=evenCount d (show 2≤d by omega)
  let f (i t : ℕ) : ℚ := F i t
  have single (i : ℕ) (cv : ∀ t, 0≤Root.Telescope.curvature (f i) t) :
      F i s*F i (y+1)≤F i (s+1)*F i y := by
    by_cases z : s<i
    · rw [show F i s=0 from evenCount_past _ _ z,Nat.zero_mul]; omega
    have pos (t : ℕ) (st : s≤t) : 0<f i t := by
      dsimp [f,F]; exact_mod_cast (evenCount_positive_iff (show 2≤d by omega) i t).2 (by omega)
    have H := Root.Telescope.pure_pay (f i) (fun _=>0) sy (fun t st _=>(pos t st).ne')
      (fun t st _=>by
        rw [sub_self]
        exact mul_nonneg (mul_nonneg (pos s le_rfl).le (pos y sy).le)
          (div_nonneg (cv t) (mul_nonneg (pos t st).le (pos _ (by omega)).le)))
    rw [sub_self,sub_nonneg] at H
    dsimp only [f] at H
    exact_mod_cast H
  exact ⟨single j (fun t=>(Root.Telescope.source_curvatures hd prior hj hK t).1),
    single (j+1) (fun t=>(Root.Telescope.source_curvatures hd prior hj hK t).2.2)⟩

end Dary.Carry.Dense
