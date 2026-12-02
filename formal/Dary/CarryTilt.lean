import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.FieldSimp

/-! Tilted carry restoration, in exact rational arithmetic. A width profile with
    c large children has d-c copies of the small state and c of the large state. -/

namespace Dary.Carry

/-- The mass of a two-state mixture, before division by the number of slots. -/
def mass (d c x y : ℚ) : ℚ := (d-c)*x + c*y

theorem mass_nonneg {d c x y : ℚ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mass d c x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hcd) hx) (mul_nonneg hc hy)

theorem mass_mono {d c x₀ y₀ x₁ y₁ : ℚ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) : mass d c x₀ y₀ ≤ mass d c x₁ y₁ :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hcd))
    (mul_le_mul_of_nonneg_left hy hc)

/-- Bounds the ratio of the two forward increments without dividing by either.
    The inputs are the forward clone estimate for the small width and the
    forward deletion estimate for the large width. -/
theorem child_ratio {p q x y : ℚ} (hp : 1 ≤ p) (hq : 4*p ≤ q)
    (hy : 0 ≤ y) (hclone : p ≤ q*x) (hdelete : (q-p)*y ≤ p+1) :
    3*y ≤ 8*x := by
  have hqpos : 0 < q := by linarith
  apply (le_of_mul_le_mul_left _ hqpos)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hy, hdelete, hp, hclone]

/-- The tilted mean bound is stated in homogeneous form, including either pure
    profile and the zero-mass case. -/
theorem tilted_mass {d c p x y : ℚ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hratio : 3*y ≤ 8*x) :
    (3*d+5*c) * mass d c (p*x) ((p+1)*y) ≤
      (p*(3*d+5*c)+8*c) * mass d c x y := by
  unfold mass
  nlinarith only [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hcd))
    (sub_nonneg.mpr hratio)]

/-- The arity-uniform polynomial certificate for the limiting width bound. -/
theorem width_certificate {d c p : ℚ} (hd : 4 ≤ d) (hc : 0 ≤ c)
    (hcd : c ≤ d) (hp : 1 ≤ p) :
    2*(d+1)*(p*(3*d+5*c)+8*c) ≤ 3*(d*p+c)*(3*d+5*c) := by
  have h₁ : 0 ≤ (p-1)*(d-2)*(3*d+5*c) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h₂ : 0 ≤ (d-4)*(3*d+6-2*c) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h₁, h₂, sq_nonneg (15*c-17)]

/-- Both rational factors in the threshold increase from q=u. -/
theorem tilt_threshold {d u q : ℚ} (hd : 4 ≤ d) (hu : d ≤ u) (hq : u ≤ q) :
    3*(u+1)/(2*(d+1)) ≤
      (q+1)*(u/(q+u-1)+u/q)/(d+u/q) := by
  have up : 0 < u := by linarith
  have qp : 0 < q := by linarith
  have dp : 0 < d := by linarith
  have hden : 0 < d*q+u := add_pos (mul_pos dp qp) up
  have hden' : 0 < d+u/q := add_pos dp (div_pos up qp)
  have hqu : 0 < q+u-1 := by linarith
  have hdu : 0 < d*u+u := add_pos (mul_pos dp up) up
  have huu : 0 < u+u-1 := by linarith
  have hfirst : (u+1)/(d*u+u) ≤ (q+1)/(d*q+u) := by
    apply (div_le_div_iff₀ hdu hden).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hq)]
  have hsecond : (3*u-1)/(u+u-1) ≤ (2*q+u-1)/(q+u-1) := by
    apply (div_le_div_iff₀ huu hqu).mpr
    nlinarith only [mul_nonneg (show 0 ≤ u-1 by linarith) (sub_nonneg.mpr hq)]
  have hthree : 3/2 ≤ (3*u-1)/(u+u-1) := by
    apply (le_div_iff₀ huu).mpr
    linarith
  have hmul := mul_le_mul hfirst (le_trans hthree hsecond)
    (show (0:ℚ) ≤ 3/2 by norm_num) (div_nonneg (by linarith) hden.le)
  calc
    3*(u+1)/(2*(d+1)) = u*((u+1)/(d*u+u)*(3/2)) := by
      field_simp [ne_of_gt hdu, ne_of_gt (show 0 < d+1 by linarith)]
      ring1
    _ ≤ u*((q+1)/(d*q+u)*((2*q+u-1)/(q+u-1))) :=
      mul_le_mul_of_nonneg_left hmul up.le
    _ = (q+1)*(u/(q+u-1)+u/q)/(d+u/q) := by
      field_simp [ne_of_gt hden, ne_of_gt hqu, ne_of_gt qp, ne_of_gt hden']
      ring1

/-- The deletion upper bound and scalar log concavity jointly convert a forward
    normalized increment into a lower bound for its backward counterpart. -/
theorem normalized_backward {q l x b : ℚ} (hl : l ≤ q+1) (hb : 0 ≤ b)
    (hdelete : (q+1-l)*x ≤ l) (hlc : x ≤ b*(1+x)) :
    (q+1-l)*x ≤ (q+1)*b := by
  have h₁ := mul_le_mul_of_nonneg_left hlc (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (q+1-l)*(1+x) ≤ q+1 by linarith) hb
  nlinarith only [h₁, h₂]

/-- The scalar data of two adjacent centered increments. -/
structure Window where
  prev : ℚ
  now : ℚ
  next : ℚ

def Window.back (a : Window) : ℚ := a.now - a.prev
def Window.fwd (a : Window) : ℚ := a.next - a.now
def Window.second (a : Window) : ℚ := a.fwd - a.back
def Window.det (a : Window) : ℚ := a.now^2 - a.prev*a.next

theorem Window.det_eq (a : Window) : a.det = a.back*a.fwd - a.now*a.second := by
  unfold Window.det Window.second Window.back Window.fwd
  ring1

/-- The three raw counting inequalities, written before any normalization. -/
structure Growth (w q : ℚ) (a : Window) : Prop where
  nonneg : 0 ≤ a.prev
  mono_back : a.prev ≤ a.now
  mono_fwd : a.now ≤ a.next
  clone_back : w*a.prev ≤ (q-1)*a.back
  clone_fwd : w*a.now ≤ q*a.fwd
  delete_fwd : (q+1)*a.fwd ≤ w*a.next

theorem Growth.clone_back_center {w q : ℚ} {a : Window} (h : Growth w q a) :
    w*a.now ≤ (q+w-1)*a.back := by
  have hback := h.clone_back
  unfold Window.back at *
  linarith

theorem Growth.delete_fwd_center {w q : ℚ} {a : Window} (h : Growth w q a) :
    (q+1-w)*a.fwd ≤ w*a.now := by
  have hf := h.delete_fwd
  unfold Window.fwd at *
  linarith

/-- The signed determinant is exactly the numerator of the normalized scalar
    log-concavity relation, including the case of zero adjacent increments. -/
theorem normalized_lc {a : Window} (hpos : 0 < a.now) (hdet : 0 ≤ a.det) :
    a.fwd/a.now ≤ a.back/a.now*(1+a.fwd/a.now) := by
  rw [show 1 + a.fwd/a.now = (a.now+a.fwd)/a.now by
    rw [add_div, div_self (ne_of_gt hpos)]]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hpos (mul_pos hpos hpos)).mpr
  have hd := a.det_eq
  unfold Window.det Window.back Window.fwd at *
  nlinarith only [mul_nonneg hpos.le hdet]

/-- Width-independent normalized form of the carry restoration inequality for
    the finite mixture of the two actual growth rates. -/
theorem normalized_restoration {d c p u q x y b e : ℚ}
    (hd : 4 ≤ d) (hc : 0 ≤ c) (hcd : c ≤ d) (hp : 1 ≤ p)
    (hu : d*p ≤ u) (hv : d*p+c ≤ u+1) (hq : u ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hclone : p ≤ q*x)
    (hdel₀ : (q+1-p)*x ≤ p) (hdel₁ : (q-p)*y ≤ p+1)
    (hlc₀ : x ≤ b*(1+x)) (hlc₁ : y ≤ e*(1+y)) :
    d*(mass d c x y-mass d c b e) ≤
      u/(q+u-1)*mass d c x y + u/q*mass d c b e := by
  have hd' : 0 < d := by linarith
  have hdp : d ≤ d*p := by nlinarith only [mul_nonneg hd'.le (sub_nonneg.mpr hp)]
  have hup := le_trans hdp hu
  have hf : 4*p ≤ q := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ p by linarith), hu, hq]
  have qp : 0 < q := by linarith
  have up : 0 < u := by linarith
  have h₀ := normalized_backward (show p ≤ q+1 by linarith) hb hdel₀ hlc₀
  have h₁ := normalized_backward (show p+1 ≤ q+1 by linarith) he
    (show (q+1-(p+1))*y ≤ p+1 by linarith) hlc₁
  have hsum := mass_mono hc hcd h₀ h₁
  have hback : (q+1)*mass d c x y - mass d c (p*x) ((p+1)*y) ≤
      (q+1)*mass d c b e := by
    unfold mass at *
    linarith only [hsum]
  have wpos : 0 < 3*d+5*c := by linarith
  have vpos : 0 < 2*(d+1) := by linarith
  have mpos := mass_nonneg hc hcd hx hy
  have hw := width_certificate hd hc hcd hp
  have hw' : (p*(3*d+5*c)+8*c)/(3*d+5*c) ≤ 3*(u+1)/(2*(d+1)) := by
    apply (div_le_div_iff₀ wpos vpos).mpr
    nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hv) wpos.le]
  have htilt := tilted_mass (p := p) hc hcd (child_ratio hp hf hy hclone hdel₁)
  have t₀ : mass d c (p*x) ((p+1)*y) ≤
      ((p*(3*d+5*c)+8*c)/(3*d+5*c))*mass d c x y := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ wpos).mpr
    linarith only [htilt]
  have t₁ := le_trans t₀ (mul_le_mul_of_nonneg_right
    (le_trans hw' (tilt_threshold hd hup hq)) mpos)
  rw [div_mul_eq_mul_div] at t₁
  have fac : 0 < d+u/q := add_pos hd' (div_pos up qp)
  have t₂ := (le_div_iff₀ fac).mp t₁
  have t₃ := mul_le_mul_of_nonneg_left hback fac.le
  apply le_of_mul_le_mul_left _ (show 0 < q+1 by linarith)
  nlinarith only [t₂, t₃]

/-- The unnormalized sum over the distinguished slot in a profile with exactly
    a small children and b large children. It uses no division by counts. -/
def slotIncrements (a b : ℕ) (f g df dg : ℚ) : ℚ :=
  (a:ℚ)*f^(a-1)*g^b*df + (b:ℚ)*f^a*g^(b-1)*dg

/-- Number of weighted assignments at the balanced host. -/
def crossing (d c : ℕ) (f g : ℚ) : ℚ := (d.choose c : ℚ)*f^(d-c)*g^c

/-- One slot changes at a carry. Every marked profile is equally weighted. -/
def crossingIncrement (d c : ℕ) (f g df dg : ℚ) : ℚ :=
  (d.choose c : ℚ)/(d:ℚ) * slotIncrements (d-c) c f g df dg

theorem slotIncrements_nonneg {a b : ℕ} {f g df dg : ℚ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hdf : 0 ≤ df) (hdg : 0 ≤ dg) :
    0 ≤ slotIncrements a b f g df dg := by
  unfold slotIncrements
  exact add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf _))
      (pow_nonneg hg _)) hdf)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf _))
      (pow_nonneg hg _)) hdg)

theorem crossingIncrement_nonneg {d c : ℕ} {f g df dg : ℚ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hdf : 0 ≤ df) (hdg : 0 ≤ dg) :
    0 ≤ crossingIncrement d c f g df dg :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (slotIncrements_nonneg hf hg hdf hdg)

theorem crossing_nonneg {d c : ℕ} {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ crossing d c f g :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf _)) (pow_nonneg hg _)

private theorem normalize_power (n : ℕ) {z : ℚ} (hz : z ≠ 0) (w : ℚ) :
    (n:ℚ)*z^(n-1)*w = z^n*((n:ℚ)*(w/z)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_one_sub_one, pow_succ]
    field_simp [hz]
    ring1

theorem slotIncrements_normalized (a b : ℕ) {f g : ℚ} (hf : f ≠ 0)
    (hg : g ≠ 0) (df dg : ℚ) :
    slotIncrements a b f g df dg =
      f^a*g^b*((a:ℚ)*(df/f)+(b:ℚ)*(dg/g)) := by
  calc
    slotIncrements a b f g df dg =
        ((a:ℚ)*f^(a-1)*df)*g^b + ((b:ℚ)*g^(b-1)*dg)*f^a := by
          unfold slotIncrements
          ring1
    _ = _ := by
      rw [normalize_power a hf, normalize_power b hg]
      ring1

/-- Exact finite-profile formula, valid also when all children have one type. -/
theorem crossingIncrement_eq_mass {d c : ℕ} (hc : c ≤ d) {f g : ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) (df dg : ℚ) :
    crossingIncrement d c f g df dg =
      (crossing d c f g/(d:ℚ))*mass d c (df/f) (dg/g) := by
  unfold crossingIncrement crossing mass
  rw [slotIncrements_normalized _ _ hf hg, Nat.cast_sub hc]
  ring1

/-- Mixed carry restoration from raw clone, deletion, scalar log concavity, and
    support. The child increments are computed from an explicit binomial
    profile, including c = 0,d. The zero-within case permits either child count
    to vanish. -/
theorem profile_restoration {d c : ℕ} {p u q : ℚ} {a f g : Window}
    (hd : 4 ≤ d) (hc : c ≤ d) (hp : 1 ≤ p)
    (hu : (d:ℚ)*p ≤ u) (hv : (d:ℚ)*p+c ≤ u+1)
    (ha : Growth u q a) (hf : Growth p q f) (hg : Growth (p+1) q g)
    (flc : 0 ≤ f.det) (glc : 0 ≤ g.det)
    (support : 0 < a.now → u ≤ q ∧ 0 < f.now ∧ 0 < g.now) :
    let db := crossingIncrement d c f.now g.now f.back g.back
    let df := crossingIncrement d c f.now g.now f.fwd g.fwd
    (d:ℚ)*a.now*(df-db) ≤ a.back*df + a.fwd*db := by
  dsimp only
  have hp₀ : 0 ≤ p := by linarith
  have hd' : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hc' : (c:ℚ) ≤ d := by exact_mod_cast hc
  have ab : 0 ≤ a.back := sub_nonneg.mpr ha.mono_back
  have af : 0 ≤ a.fwd := sub_nonneg.mpr ha.mono_fwd
  have fb : 0 ≤ f.back := sub_nonneg.mpr hf.mono_back
  have ff : 0 ≤ f.fwd := sub_nonneg.mpr hf.mono_fwd
  have gb : 0 ≤ g.back := sub_nonneg.mpr hg.mono_back
  have gf : 0 ≤ g.fwd := sub_nonneg.mpr hg.mono_fwd
  have fn : 0 ≤ f.now := le_trans hf.nonneg hf.mono_back
  have gn : 0 ≤ g.now := le_trans hg.nonneg hg.mono_back
  have db := crossingIncrement_nonneg (d := d) (c := c) fn gn fb gb
  have df := crossingIncrement_nonneg (d := d) (c := c) fn gn ff gf
  by_cases hz : a.now = 0
  · rw [hz]
    simpa using add_nonneg (mul_nonneg ab df) (mul_nonneg af db)
  have an : 0 < a.now := lt_of_le_of_ne (le_trans ha.nonneg ha.mono_back) (Ne.symm hz)
  obtain ⟨hq, fpos, gpos⟩ := support an
  have hdp : d ≤ (d:ℚ)*p := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg d (α := ℚ)) (sub_nonneg.mpr hp)]
  have up : 0 < u := by linarith
  have qp : 0 < q := by linarith
  have den : 0 < q+u-1 := by linarith
  have hclone : p ≤ q*(f.fwd/f.now) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ fpos).mpr hf.clone_fwd
  have hdel₀ : (q+1-p)*(f.fwd/f.now) ≤ p := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ fpos).mpr hf.delete_fwd_center
  have hdel₁ : (q-p)*(g.fwd/g.now) ≤ p+1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ gpos).mpr
    linarith only [hg.delete_fwd_center]
  have htilt := normalized_restoration hd' (Nat.cast_nonneg c) hc' hp hu hv hq
    (div_nonneg ff fn) (div_nonneg gf gn) (div_nonneg fb fn) (div_nonneg gb gn)
    hclone hdel₀ hdel₁ (normalized_lc fpos flc) (normalized_lc gpos glc)
  have scale := div_nonneg (crossing_nonneg (d := d) (c := c) fn gn)
    (Nat.cast_nonneg d)
  have h₁ := mul_le_mul_of_nonneg_left htilt (mul_nonneg an.le scale)
  have ba : a.now*(u/(q+u-1)) ≤ a.back := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    linarith only [ha.clone_back_center]
  have fa : a.now*(u/q) ≤ a.fwd := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ qp).mpr
    linarith only [ha.clone_fwd]
  have h₂ := mul_le_mul_of_nonneg_right ba df
  have h₃ := mul_le_mul_of_nonneg_right fa db
  rw [crossingIncrement_eq_mass hc fpos.ne' gpos.ne',
    crossingIncrement_eq_mass hc fpos.ne' gpos.ne'] at ⊢
  rw [crossingIncrement_eq_mass hc fpos.ne' gpos.ne'] at h₂ h₃
  nlinarith only [h₁, h₂, h₃]

end Dary.Carry
