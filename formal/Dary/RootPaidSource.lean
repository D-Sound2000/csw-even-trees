import Dary.RootThreePayment
import Dary.RootMultiscale

namespace Dary.Root.Telescope
open Profile Carry

def quadAt (f g : Nat → ℚ) (t : Nat) : Degree → ℚ
  | .zero => curvature f t
  | .one => mixedCurvature f g t
  | .two => curvature g t

def innerWeight (d : Nat) (f g : Nat → ℚ) (t b : Nat) :=
  weightedQuad (rationalMarks ((staticCap d (t+1)).map fun i=>(f i,g i))) b (quadAt f g t)

theorem measured_loss {d K j : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) K)
    (hj : 0<j) (hlt : j+1<K) (t b : Nat) (hb : b≤d) :
    let F := evenCount d (by omega)
    let f := fun i => (F j i:ℚ)
    let g := fun i => (F (j+1) i:ℚ)
    ((increment F (d*j+b) (t+1):Nat):ℚ)-(increment F (d*j+b) t:ℚ) ≤ innerWeight d f g t b := by
  let F := evenCount d (by omega)
  let f := fun i => (F j i:ℚ)
  let g := fun i => (F (j+1) i:ℚ)
  have L := (regular_below hd (by omega) prior j hj hlt (t+1) (by omega)).2 b hb
  have det : (fun a=>detCoeff a (rowWindow d (by omega) j (t+1))) = quadAt f g t := by
    funext a
    cases a <;> simp [quadAt,curvature,mixedCurvature,detCoeff,pairs,conv,rowWindow,countWindow,f,g,F,
      show t+1+1=t+2 by omega] <;> ring1
  rw [Window.second,countWindow_back,countWindow_fwd,det] at L
  exact L

theorem source_three (C : Nat → Nat → Nat) (j s x m : Nat) (mid : List Nat) (b : Nat) :
    (marks ((s::x::m::mid).map (columnState C j)) b:ℚ)=
    applyRows (mid.map (rationalState C j))
      (three (fun i=>(C j i:ℚ)) (fun i=>(C (j+1) i:ℚ)) s x m) b := by
  let row := columnState C j
  let castRow := fun (z : Nat×Nat)=>((z.1:ℚ),(z.2:ℚ))
  have h := marks_perm ((List.perm_append_comm (l₁:=[s,x,m]) (l₂:=mid)).map row) b
  change marks (([s,x,m]++mid).map row) b=marks ((mid++[s,x,m]).map row) b at h
  rw [show (s::x::m::mid)=[s,x,m]++mid from rfl,h,←rationalMarks_nat]
  have eq : three (fun i=>(C j i:ℚ)) (fun i=>(C (j+1) i:ℚ)) s x m=
      rationalMarks ([s,x,m].map (rationalState C j)) :=
    funext fun z=>three_marks _ _ _ _ _ z
  rw [eq,applyRows_marks,List.map_append,List.map_append]
  simp only [List.map_map,Function.comp_def]
  rfl

private theorem score_of_paid {d k s y m : Nat} (hd : 2≤d) (mid : List Nat)
    (h : let C:=evenCount d hd
        let j:=k/d
        let g:=(three (fun i=>(C j i:ℚ)) (fun i=>(C (j+1) i:ℚ)))
        (increment C k y:ℚ)-(increment C k s:ℚ) ≤
        applyRows (mid.map (rationalState C j)) (g (s+1) y m) (k%d)-
        applyRows (mid.map (rationalState C j)) (g s (y+1) m) (k%d)) :
    partitionScore d hd k (s::(y+1)::m::mid) ≤ partitionScore d hd k ((s+1)::y::m::mid) := by
  let C:=evenCount d hd
  let row:=columnState C (k/d)
  dsimp only at h
  rw [←source_three,←source_three] at h
  have H : increment C k y+marks ((s::(y+1)::m::mid).map row) (k%d)≤
      increment C k s+marks (((s+1)::y::m::mid).map row) (k%d) := by
    exact_mod_cast (show ((increment C k y:ℚ)+marks ((s::(y+1)::m::mid).map row) (k%d))≤
      (increment C k s:ℚ)+marks (((s+1)::y::m::mid).map row) (k%d) by linarith only [h])
  have old := telescoped_increment hd k y
  have new := telescoped_increment hd k s
  change C k y+increment C k y=C k (y+1) at old
  change C k s+increment C k s=C k (s+1) at new
  change ((s::(y+1)::m::mid).map (C k)).sum+marks ((s::(y+1)::m::mid).map row) (k%d) ≤
    (((s+1)::y::m::mid).map (C k)).sum+marks (((s+1)::y::m::mid).map row) (k%d)
  simp only [List.map_cons,List.sum_cons] at H ⊢
  omega

/-- The local mixed determinant pays every within-child second difference of
the target width. The only analytical premise left here is an explicit
coefficient comparison between a genuine transfer and the smaller static rows. -/
theorem source_paid {d k s y m : Nat} (hd : 3≤d) (prior : EarlierColumns d (by omega) k)
    (mid : List Nat) (sy : s≤y) (ms : s≤m) (my : m≤y+1)
    (hj : 0<k/d) (hlt : k/d+1<k) (support : k/d+1≤s)
    (payment : let F:=evenCount d (by omega)
      let j:=k/d
      let f:=fun i=>(F j i:ℚ)
      let g:=fun i=>(F (j+1) i:ℚ)
      ∀ t, s≤t → t<y → innerWeight d f g t (k%d) ≤
        applyRows (mid.map (rationalState F j)) (term3 f g s y m t) (k%d)) :
    partitionScore d (by omega) k (s::(y+1)::m::mid) ≤
      partitionScore d (by omega) k ((s+1)::y::m::mid) := by
  let F:=evenCount d (by omega)
  let j:=k/d
  let f:=fun i=>(F j i:ℚ)
  let g:=fun i=>(F (j+1) i:ℚ)
  have ind : d*j+k%d=k := by dsimp [j]; have := Nat.mod_add_div k d; omega
  apply score_of_paid (by omega)
  apply all_slots_pay f g (fun u=>(increment F k u:ℚ)) _ _ sy ms my
  · intro t hs _
    have fp : 0<(F j t:ℚ) := by exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) j t).mpr (by dsimp [j]; omega)
    have gp : 0<(F (j+1) t:ℚ) := by exact_mod_cast (evenCount_positive_iff (by omega : 2≤d) (j+1) t).mpr (by dsimp [j]; omega)
    exact ⟨fp.ne',gp.ne'⟩
  · intro t hs hy
    have localBound := measured_loss (j:=j) hd prior hj hlt t (k%d) (Nat.mod_lt _ (by omega)).le
    dsimp only at localBound
    rw [ind] at localBound
    exact localBound.trans (payment t hs hy)

end Dary.Root.Telescope
