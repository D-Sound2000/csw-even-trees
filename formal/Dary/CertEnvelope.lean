import Dary.CertNormalized
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.GCongr.CoreAttrs

namespace Dary.CertNormalized

/-- Cross-multiplication only. Transitivity names the one denominator canceled. -/
def Ratio (a b c d : Nat) : Prop := a*d ≤ c*b

private theorem combine_ratio {a b c d e f g h : Nat}
    (p : Ratio a b c d) (q : Ratio e f g h) :
    Ratio (a*e) (b*f) (c*g) (d*h) := by
  unfold Ratio at *
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul p q

private theorem trans_ratio {a b c d e f : Nat}
    (p : Ratio a b c d) (q : Ratio c d e f) (hd : 0 < d) : Ratio a b e f := by
  unfold Ratio at *
  apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
  calc
    d*(a*f) = f*(a*d) := by ring1
    _ ≤ f*(c*b) := Nat.mul_le_mul_left _ p
    _ = b*(c*f) := by ring1
    _ ≤ b*(e*d) := Nat.mul_le_mul_left _ q
    _ = d*(e*b) := by ring1

private theorem same (a b : Nat) : Ratio a b a b := Nat.le_refl _

private theorem positive_numerator {a b c d : Nat} (ad : 0 < a) (dd : 0 < d)
    (h : Ratio a b c d) : 0 < c := by
  have z := Nat.lt_of_lt_of_le (Nat.mul_pos ad dd) h
  exact Nat.pos_of_mul_pos_right z

/-- These are the comparisons needed by both rectangular certificates. They
can follow from adjacent ratios by transitivity along the integer interval. -/
structure OrderedBand (F : Nat → Nat → Nat) (j : Nat) : Prop where
  low_pos : ∀ n, j < n → 0 < F j n
  high_pos : ∀ n, j < n → 0 < F (j+1) n
  low_growth : ∀ u v, j < u → u ≤ v → Ratio (F j (v+1)) (F j v) (F j (u+1)) (F j u)
  high_growth : ∀ u v, j < u → u ≤ v →
    Ratio (F (j+1) (v+1)) (F (j+1) v) (F (j+1) (u+1)) (F (j+1) u)
  widths : ∀ u v, j < u → u ≤ v → Ratio (F (j+1) u) (F j u) (F (j+1) v) (F j v)

theorem OrderedBand.of_adjacent {F : Nat → Nat → Nat} {j : Nat}
    (fp : ∀ n, j < n → 0 < F j n) (gp : ∀ n, j < n → 0 < F (j+1) n)
    (fl : ∀ n, j < n → Ratio (F j (n+2)) (F j (n+1)) (F j (n+1)) (F j n))
    (gl : ∀ n, j < n →
      Ratio (F (j+1) (n+2)) (F (j+1) (n+1)) (F (j+1) (n+1)) (F (j+1) n))
    (tp : ∀ n, j < n → Ratio (F (j+1) n) (F j n) (F (j+1) (n+1)) (F j (n+1))) :
    OrderedBand F j := by
  refine ⟨fp,gp,?_,?_,?_⟩
  · intro u v ju uv
    induction v,uv using Nat.le_induction with
    | base => exact same _ _
    | succ v uv ih => exact trans_ratio (fl v (by omega)) ih (fp v (by omega))
  · intro u v ju uv
    induction v,uv using Nat.le_induction with
    | base => exact same _ _
    | succ v uv ih => exact trans_ratio (gl v (by omega)) ih (gp v (by omega))
  · intro u v ju uv
    induction v,uv using Nat.le_induction with
    | base => exact same _ _
    | succ v uv ih => exact trans_ratio ih (tp v (by omega)) (fp v (by omega))

theorem growth_at_cell {F : Nat → Nat → Nat} {d j l h a s x : Nat}
    (order : OrderedBand F j) (jl : j < l) (la : l ≤ a) (ls : l ≤ s) (sh : s ≤ h) (ax : a ≤ x)
    (old : growth F d j l h a) (hd : 2 ≤ d) :
    growth F d j s s x := by
  let yl := (d-1)*d*l
  let ys := (d-1)*d*s
  have ym : yl ≤ ys := Nat.mul_le_mul_left _ ls
  have yratio : Ratio (ys+1) ys (yl+1) yl := by
    unfold Ratio
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm ys yl] using
      Nat.add_le_add_left ym (yl*ys)
  have a_pos : 0 < F (j+1) a := order.high_pos a (by omega)
  have h_pos : 0 < F j h := order.low_pos h (by omega)
  have yp : 0 < yl := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have dcap := combine_ratio (combine_ratio (same 1000001 1000000) yratio)
      (order.high_growth a x (by omega) ax)
  have oldRatio : Ratio (1000001*(yl+1)*F (j+1) (a+1)) (1000000*yl*F (j+1) a)
      (F j (h+1)) (F j h) := by
    unfold growth at old
    dsimp only at old
    simpa only [Ratio, yl, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using old
  have t := trans_ratio dcap oldRatio (Nat.mul_pos (Nat.mul_pos (by decide) yp) a_pos)
  have res := trans_ratio t (order.low_growth s h (by omega) sh) h_pos
  unfold growth
  dsimp only
  simpa only [Ratio, ys, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using res

theorem spread_at_cell {F : Nat → Nat → Nat} {j l a s x : Nat}
    (order : OrderedBand F j) (jl : j < l) (ls : l ≤ s) (sx : s ≤ x) (xa : x+1 ≤ a) :
    Ratio (num F j s (x+1)) (den F j s (x+1)) (num F j l a) (den F j l a) := by
  have r := order.widths (x+1) a (by omega) xa
  have w := order.widths l s jl ls
  have w' : Ratio (F j s) (F (j+1) s) (F j l) (F (j+1) l) := by
    simpa only [Ratio, Nat.mul_comm] using w
  exact combine_ratio (combine_ratio (same 1000001 1000000) r) w'


private theorem credit_mono_t {t u j q : Nat} (h : t ≤ u) : credit t j q ≤ credit u j q := by
  unfold credit
  gcongr

theorem credit_ratio {t u j q Q : Nat} (tu : t ≤ u) (qQ : q ≤ Q) :
    Ratio (credit t j Q) (Q^3) (credit u j q) (q^3) := by
  have q1 : Q^2*q^3 ≤ q^2*Q^3 := by
    calc
      _ = (q^2*Q^2)*q := by ring1
      _ ≤ (q^2*Q^2)*Q := Nat.mul_le_mul_left _ qQ
      _ = _ := by ring1
  have q2 : Q*q^3 ≤ q*Q^3 := by
    calc
      _ = (q*Q)*(q*q) := by ring1
      _ ≤ (q*Q)*(Q*Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul qQ qQ)
      _ = _ := by ring1
  have q3 : q^3 ≤ Q^3 := Nat.pow_le_pow_left qQ 3
  unfold Ratio
  refine le_trans ?_ (Nat.mul_le_mul_right _ (credit_mono_t (j:=j) (q:=q) tu))
  unfold credit
  have a := Nat.mul_le_mul_left (6*t*j) q1
  have b := Nat.mul_le_mul_left (3*t*(t-1)*j^2) q2
  have c := Nat.mul_le_mul_left (t*(t-1)*(t-2)*j^3) q3
  nlinarith only [a,b,c]

private theorem gap_comparison {u v U V : Nat} (spread : Ratio u v U V)
    (small : u ≤ 2*v) (big : U ≤ 2*V) :
    Ratio (2*V-U) V (2*v-u) v := by
  unfold Ratio at *
  have a := congrArg (fun n => n * v) (Nat.sub_add_cancel big)
  have b := congrArg (fun n => n * V) (Nat.sub_add_cancel small)
  dsimp only at a b
  rw [Nat.add_mul] at a b
  rw [Nat.mul_assoc, Nat.mul_comm V v] at a
  rw [Nat.mul_assoc] at b
  omega

private theorem smaller_spread {u v U V : Nat} (spread : Ratio u v U V)
    (vpos : 0 < v) (Vpos : 0 < V) :
    (U ≤ 2*V → u ≤ 2*v) ∧ (U < 2*V → u < 2*v) := by
  unfold Ratio at spread
  constructor
  · intro le
    have p := Nat.mul_le_mul_right v le
    have mid : 2*V*v = (2*v)*V := by ring1
    rw [mid] at p
    exact Nat.le_of_mul_le_mul_right (le_trans spread p) Vpos
  · intro lt
    have p := Nat.mul_lt_mul_of_pos_right lt vpos
    have mid : 2*V*v = (2*v)*V := by ring1
    rw [mid] at p
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt spread p)

theorem payment_at_cell {F : Nat → Nat → Nat} {d j l h a s x : Nat}
    (order : OrderedBand F j) (jl : j < l) (ls : l ≤ s) (sh : s ≤ h)
    (sx : s ≤ x) (xa : x+1 ≤ a)
    (old : payment F d j l h a) : payment F d j s s (x+1) := by
  let U := num F j l a
  let V := den F j l a
  let u := num F j s (x+1)
  let v := den F j s (x+1)
  have Pos : 0 < V := Nat.mul_pos (Nat.mul_pos (by decide) (order.low_pos a (by omega)))
    (order.high_pos l jl)
  have pos : 0 < v := Nat.mul_pos (Nat.mul_pos (by decide) (order.low_pos (x+1) (by omega)))
    (order.high_pos s (by omega))
  have spread : Ratio u v U V := spread_at_cell order jl ls sx xa
  have small := smaller_spread spread pos Pos
  rcases old with ⟨aWidth,_,cheap⟩ | ⟨geometry,strict,paid⟩
  · exact Or.inl ⟨le_trans xa aWidth, pos, small.1 cheap⟩
  have monoBase := Nat.mul_le_mul_left d ls
  have monoX := Nat.mul_le_mul_left 2 xa
  have tmono : exponent d l a ≤ exponent d s (x+1) := by
    unfold exponent
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  have strict' := small.2 strict
  refine Or.inr ⟨by omega,strict',?_⟩
  have cc := credit_ratio (j:=j) tmono (Nat.add_le_add_right sh 1)
  have gg := gap_comparison spread strict'.le strict.le
  have cr := combine_ratio cc gg
  have money : Ratio 24 1 (credit (exponent d l a) j (h+1)*(2*V-U)) ((h+1)^3*V) := by
    simpa only [Ratio, Nat.one_mul, Nat.mul_one, U, V, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using paid
  have scale : 0 < (h+1)^3*V := Nat.mul_pos (Nat.pow_pos (by omega)) Pos
  have final := trans_ratio money cr scale
  simpa only [Ratio, Nat.one_mul, Nat.mul_one, u, v, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using final

/-- Exact `cell` of the original d≥4 normalized checker, at every one of the
integer points in the interval, from the kernel-checked corner arithmetic. -/
theorem cell_of_corner {F : Nat → Nat → Nat} {d j s x : Nat} (hd : 4 ≤ d)
    (order : OrderedBand F j) (sx : s ≤ x) (hc : corner F d j s x) :
    Dary.Terminal.cell F d j s x = true := by
  have d3 : d ≠ 3 := by omega
  rcases hc with dense | ⟨js,hg|hp⟩
  · have bound : 2*(x+1) ≤ max d 6*j := by
      simp only [denseCut, if_neg d3] at dense
      omega
    simp [Dary.Terminal.cell,Dary.Terminal.denseTest,bound]
  · obtain ⟨l,h,a,jl,la,ls,sh,ax,hg⟩ := hg
    have grow := growth_at_cell order jl la ls sh ax hg (by omega)
    simp [Dary.Terminal.cell,Dary.Terminal.growthTest,growth] at grow ⊢
    tauto
  · obtain ⟨l,h,a,jl,_,ls,sh,xa,hp⟩ := hp
    have pay := payment_at_cell order jl ls sh sx xa hp
    rcases pay with ⟨cap,_,cheap⟩ | ⟨geo,strict,paid⟩
    · simp [Dary.Terminal.cell,Dary.Terminal.withinTest,js,cap,num,den] at cheap ⊢
      tauto
    · simp [Dary.Terminal.cell,Dary.Terminal.amplificationTest,js,geo,strict,paid,
        exponent,if_neg d3,credit,num,den] at *
      tauto

end Dary.CertNormalized
