import Dary.CarryProfile

/-! The Hessian comparison in the mixed carry. We strip the one or two
    distinguished slots before comparing multiplicities. All identities still
    hold at a zero child count and at pure profiles. -/
namespace Dary.Carry

def firstPower (n : ℕ) (x : ℚ) : ℚ := (n:ℚ)*x^(n-1)
def secondPower (n : ℕ) (x : ℚ) : ℚ := (n:ℚ)*((n:ℚ)-1)*x^(n-2)

theorem first_times_power (a b : ℕ) (x : ℚ) :
    firstPower a x * x^b = (a:ℚ)*x^(a+b-1) := by
  cases a with
  | zero => simp [firstPower]
  | succ a =>
    unfold firstPower
    rw [mul_assoc, ←pow_add, show a+1-1+b = (a+1)+b-1 by omega]

theorem first_times_first (a b : ℕ) (x : ℚ) :
    firstPower a x * firstPower b x = (a:ℚ)*(b:ℚ)*x^(a+b-2) := by
  cases a with
  | zero => simp [firstPower]
  | succ a =>
    cases b with
    | zero => simp [firstPower]
    | succ b =>
      unfold firstPower
      rw [mul_mul_mul_comm, ←pow_add, show a+1-1+(b+1-1) = (a+1)+(b+1)-2 by omega]

theorem second_times_power (a b : ℕ) (x : ℚ) :
    secondPower a x * x^b = (a:ℚ)*((a:ℚ)-1)*x^(a+b-2) := by
  cases a with
  | zero => simp [secondPower]
  | succ a =>
    cases a with
    | zero => simp [secondPower]
    | succ a =>
      unfold secondPower
      rw [mul_assoc, ←pow_add, show a+1+1-2+b = (a+1+1)+b-2 by omega]

/-- Powers and their one- and two-slot derivatives for one profile. -/
structure Slots where
  small : ℕ
  large : ℕ
  mult : ℚ

def Slots.val (s : Slots) (f g : ℚ) := s.mult * (f^s.small * g^s.large)
def Slots.lo (s : Slots) (f g : ℚ) := s.mult * (firstPower s.small f * g^s.large)
def Slots.hi (s : Slots) (f g : ℚ) := s.mult * (f^s.small * firstPower s.large g)
def Slots.loLo (s : Slots) (f g : ℚ) := s.mult * (secondPower s.small f * g^s.large)
def Slots.loHi (s : Slots) (f g : ℚ) := s.mult * (firstPower s.small f * firstPower s.large g)
def Slots.hiHi (s : Slots) (f g : ℚ) := s.mult * (f^s.small * secondPower s.large g)

theorem near_counts {a b : ℕ} (hab : a ≤ b+1) (hba : b ≤ a+1) :
    (a:ℚ)*((a:ℚ)-1)+(b:ℚ)*((b:ℚ)-1) ≤ 2*a*b := by
  rcases (show a = b ∨ a = b+1 ∨ b = a+1 by omega) with h | h | h
  · subst b
    nlinarith only [Nat.cast_nonneg a (α := ℚ)]
  · subst a
    push_cast
    nlinarith only [Nat.cast_nonneg b (α := ℚ)]
  · subst b
    push_cast
    nlinarith only [Nat.cast_nonneg a (α := ℚ)]

private theorem lo_lo_product (s t : Slots) (f g : ℚ) :
    s.lo f g * t.lo f g =
    ((s.mult*t.mult)*(f^(s.small+t.small-2)*g^(s.large+t.large))) *
      ((s.small:ℚ)*t.small) := by
  unfold Slots.lo
  rw [mul_mul_mul_comm, mul_mul_mul_comm (firstPower _ _) _ (firstPower _ _),
    first_times_first, ←pow_add]
  ring1

private theorem loLo_val_product (s t : Slots) (f g : ℚ) :
    s.loLo f g * t.val f g =
    ((s.mult*t.mult)*(f^(s.small+t.small-2)*g^(s.large+t.large))) *
      ((s.small:ℚ)*(s.small-1:ℚ)) := by
  unfold Slots.loLo Slots.val
  rw [mul_mul_mul_comm, mul_mul_mul_comm (secondPower _ _) _ (f^_), second_times_power, ←pow_add]
  ring1

theorem slots_loLo_le (s t : Slots) {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hs : 0 ≤ s.mult) (ht : 0 ≤ t.mult)
    (hst : s.small ≤ t.small+1) (hts : t.small ≤ s.small+1) :
    s.loLo f g * t.val f g + t.loLo f g * s.val f g ≤ 2 * (s.lo f g * t.lo f g) := by
  rw [loLo_val_product, loLo_val_product, lo_lo_product,
    Nat.add_comm t.small s.small, Nat.add_comm t.large s.large, mul_comm t.mult s.mult]
  have hn : 0 ≤ (s.mult*t.mult)*(f^(s.small+t.small-2)*g^(s.large+t.large)) :=
    mul_nonneg (mul_nonneg hs ht) (mul_nonneg (pow_nonneg hf _) (pow_nonneg hg _))
  have h := mul_le_mul_of_nonneg_left (near_counts hst hts) hn
  linarith only [h]

def Slots.swap (s : Slots) : Slots := ⟨s.large,s.small,s.mult⟩

theorem slots_hiHi_le (s t : Slots) {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hs : 0 ≤ s.mult) (ht : 0 ≤ t.mult)
    (hst : s.large ≤ t.large+1) (hts : t.large ≤ s.large+1) :
    s.hiHi f g * t.val f g + t.hiHi f g * s.val f g ≤ 2 * (s.hi f g * t.hi f g) := by
  have h := slots_loLo_le s.swap t.swap hg hf hs ht hst hts
  simpa only [Slots.swap, Slots.loLo, Slots.hiHi, Slots.lo, Slots.hi, Slots.val,
    mul_comm, mul_left_comm, mul_assoc] using h

private theorem lo_hi_product (s t : Slots) (f g : ℚ) :
    s.lo f g * t.hi f g =
    ((s.mult*t.mult)*(f^(s.small+t.small-1)*g^(s.large+t.large-1))) *
      ((s.small:ℚ)*t.large) := by
  unfold Slots.lo Slots.hi
  rw [mul_mul_mul_comm, mul_mul_mul_comm (firstPower _ _) _ (f^_), first_times_power,
    mul_comm (g^s.large) _, first_times_power, Nat.add_comm t.large s.large]
  ring1

private theorem loHi_val_product (s t : Slots) (f g : ℚ) :
    s.loHi f g * t.val f g =
    ((s.mult*t.mult)*(f^(s.small+t.small-1)*g^(s.large+t.large-1))) *
      ((s.small:ℚ)*s.large) := by
  unfold Slots.loHi Slots.val
  rw [mul_mul_mul_comm, mul_mul_mul_comm (firstPower _ _) _ (f^_), first_times_power,
    first_times_power]
  ring1

theorem slots_loHi_le (s t : Slots) {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hs : 0 ≤ s.mult) (ht : 0 ≤ t.mult)
    (hd : s.small+s.large=t.small+t.large) :
    s.loHi f g*t.val f g+t.loHi f g*s.val f g ≤
       s.lo f g*t.hi f g+t.lo f g*s.hi f g := by
  rw [loHi_val_product, loHi_val_product, lo_hi_product, lo_hi_product,
    Nat.add_comm t.small s.small, Nat.add_comm t.large s.large, mul_comm t.mult s.mult]
  have hn : 0 ≤ (s.mult*t.mult)*(f^(s.small+t.small-1)*g^(s.large+t.large-1)) :=
    mul_nonneg (mul_nonneg hs ht) (mul_nonneg (pow_nonneg hf _) (pow_nonneg hg _))
  have hc : (s.small:ℚ)+s.large=t.small+t.large := by exact_mod_cast hd
  have eq : (t.small:ℚ) = s.small+s.large-t.large := by linarith
  have count : (s.small:ℚ)*s.large+t.small*t.large ≤ s.small*t.large+t.small*s.large := by
    rw [eq]
    nlinarith only [sq_nonneg ((s.large:ℚ)-t.large)]
  have h := mul_le_mul_of_nonneg_left count hn
  linarith only [h]

def profile (d c : ℕ) : Slots := ⟨d-c,c,(d.choose c:ℚ)⟩

def Slots.hessian (s : Slots) (f g k₀ k₁ k₂ : ℚ) : ℚ :=
  s.loLo f g*k₀ + s.loHi f g*k₁ + s.hiHi f g*k₂

def Slots.linear (s : Slots) (d : ℚ) (f g x y : ℚ) : ℚ :=
  (s.lo f g*x + s.hi f g*y)/d

def Slots.window (s : Slots) (d : ℚ) (f g : Window) : Window :=
  ⟨s.linear d f.now g.now f.prev g.prev, s.linear d f.now g.now f.now g.now,
    s.linear d f.now g.now f.next g.next⟩

def polarDet (a b : Window) : ℚ := 2*a.now*b.now-a.prev*b.next-b.prev*a.next

theorem profile_val (d c : ℕ) (f g : ℚ) :
    (profile d c).val f g = crossing d c f g := by
  unfold profile Slots.val crossing
  ring1

theorem profile_linear (d c : ℕ) (f g x y : ℚ) :
    (profile d c).linear d f g x y = crossingIncrement d c f g x y := by
  unfold profile Slots.linear Slots.hi Slots.lo firstPower crossingIncrement slotIncrements
  ring1

theorem profile_window (n c : ℕ) (f g : Window) :
    (profile (n+1) c).window (n+1) f g = profWindow (n+1) c f g := by
  rw [profWindow_eq_oneSlot]
  unfold Slots.window
  simp only [←Nat.cast_add_one, profile_linear, crossingIncrement_eq_oneSlot]

theorem polarized_slot_identity (s t : Slots) {d : ℚ} (hd : d ≠ 0) (f g : Window) :
    d^2*polarDet (s.window d f g) (t.window d f g) =
    2*(s.lo f.now g.now*t.lo f.now g.now)*f.det +
    (s.lo f.now g.now*t.hi f.now g.now+t.lo f.now g.now*s.hi f.now g.now)*polarDet f g +
    2*(s.hi f.now g.now*t.hi f.now g.now)*g.det := by
  unfold polarDet Slots.window Slots.linear Window.det
  field_simp [hd]
  ring1

/-- The two-independent-slot determinant pays for the two-distinct-slot
    Hessian. No positivity of counts is needed beyond nonnegativity. -/
theorem polarized_slot_bound (s t : Slots) {d : ℚ} (hd : d ≠ 0) (f g : Window)
    (hf : 0 ≤ f.now) (hg : 0 ≤ g.now) (hs : 0 ≤ s.mult) (ht : 0 ≤ t.mult)
    (heq : s.small+s.large=t.small+t.large)
    (h₁ : s.small ≤ t.small+1) (h₂ : t.small ≤ s.small+1)
    (h₃ : s.large ≤ t.large+1) (h₄ : t.large ≤ s.large+1)
    (k₀ : 0 ≤ f.det) (k₁ : 0 ≤ polarDet f g) (k₂ : 0 ≤ g.det) :
    t.val f.now g.now * s.hessian f.now g.now f.det (polarDet f g) g.det +
    s.val f.now g.now * t.hessian f.now g.now f.det (polarDet f g) g.det ≤
    d^2 * polarDet (s.window d f g) (t.window d f g) := by
  rw [polarized_slot_identity _ _ hd]
  have p₀ := mul_le_mul_of_nonneg_right (slots_loLo_le s t hf hg hs ht h₁ h₂) k₀
  have p₁ := mul_le_mul_of_nonneg_right (slots_loHi_le s t hf hg hs ht heq) k₁
  have p₂ := mul_le_mul_of_nonneg_right (slots_hiHi_le s t hf hg hs ht h₃ h₄) k₂
  unfold Slots.hessian
  linarith only [p₀,p₁,p₂]

theorem profile_slot_bound {d : ℕ} (hd : 0 < d) (k : Degree) (m : Bool → ℕ)
    (hm : ∀ i, m i ≤ d) (hnear : ∀ i j, m i ≤ m j+1) (f g : Window)
    (hf : 0 ≤ f.now) (hg : 0 ≤ g.now) (k₀ : 0 ≤ f.det)
    (k₁ : 0 ≤ polarDet f g) (k₂ : 0 ≤ g.det) :
    conv k (fun i => crossing d (m i) f.now g.now)
      (fun i => (profile d (m i)).hessian f.now g.now f.det (polarDet f g) g.det) ≤
      (d:ℚ)^2 * detCoeff k (fun i => profWindow d (m i) f g) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have dp : (n+1:ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have pair (i j : Bool) := polarized_slot_bound (profile (n+1) (m i)) (profile (n+1) (m j))
    dp f g hf hg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by dsimp [profile]; have := hm i; have := hm j; omega)
    (by dsimp [profile]; have := hm i; have := hm j; have := hnear j i; omega)
    (by dsimp [profile]; have := hm i; have := hm j; have := hnear i j; omega)
    (hnear i j) (hnear j i) k₀ k₁ k₂
  simp only [profile_val, profile_window] at pair
  cases k with
  | zero =>
    have h := pair false false
    simp only [conv,pairs,detCoeff,polarDet,Nat.cast_add_one] at *
    linarith only [h]
  | one =>
    have h := pair false true
    simp only [conv,pairs,detCoeff,polarDet,Nat.cast_add_one] at *
    linarith only [h]
  | two =>
    have h := pair true true
    simp only [conv,pairs,detCoeff,polarDet,Nat.cast_add_one] at *
    linarith only [h]

end Dary.Carry
