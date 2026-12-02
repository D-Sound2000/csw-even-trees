import Dary.RootPaidSource

namespace Dary.Root.Telescope
open Profile Carry

theorem free_transfer {d k s y : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) k)
    (mid : List Nat) (len : mid.length+2=d) (range : ∀a∈mid,s≤a ∧ a≤y+1)
    (sy : s≤y) (hj : 0<k/d) (hlt : k/d+1<k) (support : k/d+1≤s)
    (spread : Scale.widthRatio (evenCount d (by omega)) (k/d) (y+1) ≤
      2*Scale.widthRatio (evenCount d (by omega)) (k/d) s)
    (free : y+1<k) :
    partitionScore d (by omega) k (s::(y+1)::mid) ≤ partitionScore d (by omega) k ((s+1)::y::mid) := by
  let F:=evenCount d (by omega)
  let p:=k/d
  let f:=fun i=>(F p i:ℚ)
  let g:=fun i=>(F (p+1) i:ℚ)
  cases mid with
  | nil => simp at len; omega
  | cons m tail =>
    have ⟨ms,my⟩ := range m (by simp)
    have pos (u) (su : s≤u) : 0<f u ∧ 0<g u := by
      constructor
      · dsimp only [f,F]; exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) p u).mpr (by dsimp [p]; omega)
      · dsimp only [g,F]; exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) (p+1) u).mpr (by dsimp [p]; omega)
    have h := three_nondecreasing f g sy ms my (fun t hs _=>pos t hs)
      (fun a b sa ab _=>TP.ratios_ordered hd prior hlt (by dsimp [p]; omega : p≤a) ab) spread
      (fun t _ _=>source_curvatures hd prior hj hlt t)
    have all (i : Nat) : three f g s (y+1) m i≤three f g (s+1) y m i := by
      rcases i with _|(_|(_|(_|i)))
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
      · rfl
    have extended := applyRows_mono (tail.map (rationalState F p)) (by
      intro r hr
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩) all (k%d)
    have cost {u : Nat} (hu : u+1<k) : increment F k u=0 := by
      simp [increment,F,evenCount_past _ _ hu,evenCount_past d (by omega) (show u<k by omega)]
    apply score_of_paid (by omega)
    dsimp only
    change (increment F k y:ℚ)-(increment F k s:ℚ) ≤ _
    rw [cost free,cost (by omega : s+1<k)]
    simp only [Nat.cast_zero,sub_self]
    exact sub_nonneg.mpr extended

end Dary.Root.Telescope
