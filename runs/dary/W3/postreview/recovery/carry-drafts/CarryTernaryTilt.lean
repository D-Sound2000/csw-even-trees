import Dary.CarryTilt

namespace Dary.Carry

theorem ternary_child_ratio {p q x y : ℚ} (hp : 1 ≤ p) (hq : 3*p ≤ q)
    (hy : 0 ≤ y) (hclone : p ≤ q*x) (hdelete : (q-p)*y ≤ p+1) :
    y ≤ 3*x := by
  have qp : 0 < q := by linarith
  apply le_of_mul_le_mul_left _ qp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hy,hdelete,hp,hclone]

theorem ternary_tilted_mass {c p x y : ℚ} (hc : 0 ≤ c) (hcd : c ≤ 3)
    (hxy : y ≤ 3*x) :
    (3+2*c)*mass 3 c (p*x) ((p+1)*y) ≤
      (p*(3+2*c)+3*c)*mass 3 c x y := by
  unfold mass
  nlinarith only [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hcd)) (sub_nonneg.mpr hxy)]

theorem ternary_center_threshold {u q : ℚ} (hu : 3 ≤ u) (hq : u ≤ q) :
    (u+1)*(3*u-1)/(4*(2*u-1)) ≤ (q+1)*(u/(q+u-1)+u/q)/(3+u/q) := by
  have up : 0 < u := by linarith
  have qp : 0 < q := by linarith
  have h₁ : 0 < 3*u+u := by linarith
  have h₂ : 0 < 3*q+u := by linarith
  have h₃ : 0 < 2*u-1 := by linarith
  have h₄ : 0 < q+u-1 := by linarith
  have h₅ : 0 < 3+u/q := by have := div_pos up qp; linarith
  have lo : (u+1)/(3*u+u) ≤ (q+1)/(3*q+u) := by
    apply (div_le_div_iff₀ h₁ h₂).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hq)]
  have hi : (3*u-1)/(2*u-1) ≤ (2*q+u-1)/(q+u-1) := by
    apply (div_le_div_iff₀ h₃ h₄).mpr
    nlinarith only [mul_nonneg (show 0 ≤ u-1 by linarith) (sub_nonneg.mpr hq)]
  have h := mul_le_mul lo hi (div_nonneg (by linarith) h₃.le) (div_nonneg (by linarith) h₂.le)
  calc
    (u+1)*(3*u-1)/(4*(2*u-1)) = u*((u+1)/(3*u+u)*((3*u-1)/(2*u-1))) := by
      field_simp [h₁.ne',h₃.ne']
      ring1
    _ ≤ u*((q+1)/(3*q+u)*((2*q+u-1)/(q+u-1))) := mul_le_mul_of_nonneg_left h up.le
    _ = (q+1)*(u/(q+u-1)+u/q)/(3+u/q) := by
      field_simp [h₂.ne',h₄.ne',qp.ne',h₅.ne']
      ring1

theorem ternary_width_certificate {p c : ℕ} (hp : 1 ≤ p) (hc : c ≤ 3)
    {u : ℚ} (hu : 3*(p:ℚ) ≤ u) (hv : 3*(p:ℚ)+c ≤ u+1) :
    ((p:ℚ)*(3+2*c)+3*c)/(3+2*c) ≤ (u+1)*(3*u-1)/(4*(2*u-1)) := by
  have pp : (1:ℚ) ≤ p := by exact_mod_cast hp
  have up : 3 ≤ u := by linarith
  have den : 0 < 4*(2*u-1) := by linarith
  have crude : 3*(u+1)/8 ≤ (u+1)*(3*u-1)/(4*(2*u-1)) := by
    apply (le_div_iff₀ den).mpr
    nlinarith only [up]
  by_cases ex : p=1 ∧ c=1
  · rcases ex with ⟨rfl,rfl⟩
    norm_num only [Nat.cast_one] at *
    apply (div_le_div_iff₀ (by norm_num) den).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 5*u-3 by linarith) (sub_nonneg.mpr up)]
  apply le_trans _ crude
  have casesC : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
  rcases casesC with rfl | rfl | rfl | rfl
  · norm_num at hv ⊢
    linarith
  · have p₂ : 2 ≤ p := by omega
    have pp₂ : (2:ℚ) ≤ p := by exact_mod_cast p₂
    norm_num at hv ⊢
    linarith
  · norm_num at hv ⊢
    linarith
  · norm_num at hv ⊢
    linarith

theorem ternary_normalized_restoration {p c : ℕ} (hp : 1 ≤ p) (hc : c ≤ 3)
    {u q x y b e : ℚ} (hu : 3*(p:ℚ) ≤ u) (hv : 3*(p:ℚ)+c ≤ u+1) (hq : u ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (he : 0 ≤ e)
    (clone : (p:ℚ) ≤ q*x)
    (del₀ : (q+1-p)*x ≤ p) (del₁ : (q-p)*y ≤ p+1)
    (lc₀ : x ≤ b*(1+x)) (lc₁ : y ≤ e*(1+y)) :
    3*(mass 3 c x y - mass 3 c b e) ≤
      u/(q+u-1)*mass 3 c x y + u/q*mass 3 c b e := by
  have pp : (1:ℚ) ≤ p := by exact_mod_cast hp
  have cc : (c:ℚ) ≤ 3 := by exact_mod_cast hc
  have cn : (0:ℚ) ≤ c := Nat.cast_nonneg _
  have up : 3 ≤ u := by linarith
  have qp : 0 < q := by linarith
  have bound₀ := normalized_backward (show (p:ℚ) ≤ q+1 by linarith) hb del₀ lc₀
  have bound₁ := normalized_backward (show (p:ℚ)+1 ≤ q+1 by linarith) he
    (show (q+1-((p:ℚ)+1))*y ≤ (p:ℚ)+1 by linarith) lc₁
  have s := mass_mono cn cc bound₀ bound₁
  have back : (q+1)*mass 3 c x y - mass 3 c ((p:ℚ)*x) (((p:ℚ)+1)*y) ≤
      (q+1)*mass 3 c b e := by
    unfold mass at *
    linarith only [s]
  have mpos := mass_nonneg cn cc hx hy
  have ratio := ternary_child_ratio pp (le_trans hu hq) hy clone del₁
  have tilt := ternary_tilted_mass (p := (p:ℚ)) cn cc ratio
  have den : 0 < 3+2*(c:ℚ) := by linarith
  have t₀ : mass 3 c ((p:ℚ)*x) (((p:ℚ)+1)*y) ≤
      (((p:ℚ)*(3+2*c)+3*c)/(3+2*c))*mass 3 c x y := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ den).mpr
    linarith only [tilt]
  have t₁ := le_trans t₀ (mul_le_mul_of_nonneg_right
    (le_trans (ternary_width_certificate hp hc hu hv) (ternary_center_threshold up hq)) mpos)
  rw [div_mul_eq_mul_div] at t₁
  have fac : 0 < 3+u/q := by have := div_pos (show 0 < u by linarith) qp; linarith
  have t₂ := (le_div_iff₀ fac).mp t₁
  have t₃ := mul_le_mul_of_nonneg_left back fac.le
  apply le_of_mul_le_mul_left _ (show 0 < q+1 by linarith)
  nlinarith only [t₂,t₃]

/-- The ternary raw-profile restoration, including zero support and both pure
    profiles. -/
theorem ternary_profile_restoration {c p : ℕ} {u q : ℚ} {a f g : Window}
    (hc : c ≤ 3) (hp : 1 ≤ p) (hu : 3*(p:ℚ) ≤ u) (hv : 3*(p:ℚ)+c ≤ u+1)
    (ha : Growth u q a) (hf : Growth p q f) (hg : Growth ((p:ℚ)+1) q g)
    (flc : 0 ≤ f.det) (glc : 0 ≤ g.det)
    (support : 0 < a.now → u ≤ q ∧ 0 < f.now ∧ 0 < g.now) :
    let db := crossingIncrement 3 c f.now g.now f.back g.back
    let df := crossingIncrement 3 c f.now g.now f.fwd g.fwd
    3*a.now*(df-db) ≤ a.back*df + a.fwd*db := by
  dsimp only
  have pp : (1:ℚ) ≤ p := by exact_mod_cast hp
  have ab : 0 ≤ a.back := sub_nonneg.mpr ha.mono_back
  have af : 0 ≤ a.fwd := sub_nonneg.mpr ha.mono_fwd
  have fb : 0 ≤ f.back := sub_nonneg.mpr hf.mono_back
  have ff : 0 ≤ f.fwd := sub_nonneg.mpr hf.mono_fwd
  have gb : 0 ≤ g.back := sub_nonneg.mpr hg.mono_back
  have gf : 0 ≤ g.fwd := sub_nonneg.mpr hg.mono_fwd
  have fn : 0 ≤ f.now := le_trans hf.nonneg hf.mono_back
  have gn : 0 ≤ g.now := le_trans hg.nonneg hg.mono_back
  have db := crossingIncrement_nonneg (d := 3) (c := c) fn gn fb gb
  have df := crossingIncrement_nonneg (d := 3) (c := c) fn gn ff gf
  by_cases hz : a.now = 0
  · rw [hz]
    simpa using add_nonneg (mul_nonneg ab df) (mul_nonneg af db)
  have an : 0 < a.now := lt_of_le_of_ne (le_trans ha.nonneg ha.mono_back) (Ne.symm hz)
  obtain ⟨hq, fpos, gpos⟩ := support an
  have up : 0 < u := by linarith
  have qp : 0 < q := by linarith
  have den : 0 < q+u-1 := by linarith
  have hclone : (p:ℚ) ≤ q*(f.fwd/f.now) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ fpos).mpr hf.clone_fwd
  have hdel₀ : (q+1-p)*(f.fwd/f.now) ≤ (p:ℚ) := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ fpos).mpr hf.delete_fwd_center
  have hdel₁ : (q-p)*(g.fwd/g.now) ≤ (p:ℚ)+1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ gpos).mpr
    linarith only [hg.delete_fwd_center]
  have htilt := ternary_normalized_restoration hp hc hu hv hq
    (div_nonneg ff fn) (div_nonneg gf gn) (div_nonneg fb fn) (div_nonneg gb gn)
    hclone hdel₀ hdel₁ (normalized_lc fpos flc) (normalized_lc gpos glc)
  have scale := div_nonneg (crossing_nonneg (d := 3) (c := c) fn gn)
    (show (0:ℚ) ≤ 3 by norm_num)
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