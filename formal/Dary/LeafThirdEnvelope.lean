import Dary.LeafThirdPay

namespace Dary.Root.Triple
open Dary.Profile Dary.Carry

def derivMax (A H : ℚ) : RRow := (H,A*H^2)
def stateMax (A H : ℚ) : RRow := (H^2/2,A*H^3/3)
def envelope (A H : ℚ) (m b : Nat) : ℚ :=
  rationalMarks (derivMax A H :: derivMax A H :: List.replicate m (stateMax A H)) b

theorem deriv_pos (A H : ℚ) (a : 0≤A) (h : 0≤H) : PositiveRow (derivMax A H) :=
  ⟨h, by dsimp [derivMax]; positivity⟩

theorem value_pos (A H : ℚ) (a : 0≤A) (h : 0≤H) : PositiveRow (stateMax A H) := by
  exact ⟨div_nonneg (sq_nonneg H) (by norm_num),
    div_nonneg (mul_nonneg a (pow_nonneg h 3)) (by norm_num)⟩

theorem env_nonnegative {A H : ℚ} (ha : 0≤A) (hh : 0≤H) (m b : Nat) : 0≤envelope A H m b := by
  apply rationalMarks_nonneg
  intro z hz
  simp only [List.mem_cons,List.mem_replicate] at hz
  rcases hz with rfl | rfl | ⟨_,rfl⟩
  · exact deriv_pos _ _ ha hh
  · exact deriv_pos _ _ ha hh
  · exact value_pos _ _ ha hh

theorem scaled_slots (xs : List (ℚ×RRow)) (tail : List RRow) (b : Nat) :
    rationalMarks ((xs.map fun x => scaleRow x.1 x.2)++tail) b =
      (xs.map Prod.fst).foldr (·*·) 1 * rationalMarks (xs.map Prod.snd++tail) b := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b <;> simp only [List.map_cons,List.cons_append,rationalMarks,ih,List.foldr_cons] <;> simp only [scaleRow] <;> ring1

theorem shrink {A h H : ℚ} (ha : 0≤A) (hh : 0≤h) (hH : 0≤H) (hs : 3*h≤2*H)
    {m b : Nat} (hm : 2≤m) : envelope A h m b ≤ (1/9)*envelope A H m b := by
  let U := derivMax A H
  let L := stateMax A H
  have hl : h≤H := by linarith
  have hsq : h^2≤(4/9)*H^2 := by
    have := mul_le_mul hs hs (by linarith) (by linarith)
    nlinarith only [this]
  have hcu : h^3≤(4/9)*H^3 := by
    have := mul_le_mul hsq hl hh (by positivity)
    nlinarith only [this]
  have u : rowLE (derivMax A h) (scaleRow (2/3) U) := by
    constructor
    · change h≤(2/3)*H; linarith
    · change A*h^2≤(2/3)*(A*H^2)
      have := mul_le_mul_of_nonneg_left hsq ha
      nlinarith only [this,mul_nonneg ha (sq_nonneg H)]
  have l : rowLE (stateMax A h) (scaleRow (4/9) L) := by
    constructor
    · change h^2/2≤(4/9)*(H^2/2); linarith only [hsq]
    · change A*h^3/3≤(4/9)*(A*H^3/3)
      nlinarith only [mul_le_mul_of_nonneg_left hcu ha]
  have l' : rowLE (stateMax A h) L := by
    obtain ⟨hc,hh'⟩ := l
    have good := value_pos A H ha hH
    exact ⟨hc.trans (by dsimp [scaleRow]; linarith only [good.1]),
      hh'.trans (by dsimp [scaleRow]; linarith only [good.2])⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  let tail := List.replicate m L
  let Z : List (ℚ×RRow) := [(2/3,U),(2/3,U),(4/9,L),(4/9,L)]
  have mono : envelope A h (m+2) b ≤ rationalMarks ((Z.map fun x => scaleRow x.1 x.2)++tail) b := by
    apply mono_coeff (.cons u (.cons u (.cons l (.cons l
      (replicate_forall₂ (R:=rowLE) m l')))))
    intro z hz
    change z∈derivMax A h::derivMax A h::List.replicate (m+2) (stateMax A h) at hz
    simp only [List.mem_cons,List.mem_replicate] at hz
    rcases hz with rfl | rfl | ⟨_,rfl⟩
    · exact deriv_pos _ _ ha hh
    · exact deriv_pos _ _ ha hh
    · exact value_pos _ _ ha hh
  rw [scaled_slots] at mono
  change _ ≤ ((2/3)*((2/3)*((4/9)*((4/9)*1))))*envelope A H (m+2) b at mono
  exact mono.trans (mul_le_mul_of_nonneg_right (by norm_num) (env_nonnegative ha hH _ _))

/-- With one static third-arity slot a half-scale recursive argument
already supplies the ninth of the budget left by the carry. -/
theorem shrink_half {A h H : ℚ} (ha : 0≤A) (hh : 0≤h) (hH : 0≤H)
    (hs : 2*h≤H) (b : Nat) : envelope A h 1 b ≤ (1/9)*envelope A H 1 b := by
  let U := derivMax A H
  let L := stateMax A H
  have hc : h≤(1/2)*H := by linarith
  have hsq := mul_le_mul hc hc hh (by positivity)
  have hcu := mul_le_mul hsq hc hh (by positivity)
  have u : rowLE (derivMax A h) (scaleRow (1/2) U) := by
    constructor
    · exact hc
    · change A*h^2≤(1/2)*(A*H^2)
      nlinarith only [mul_le_mul_of_nonneg_left hsq ha,mul_nonneg ha (sq_nonneg H)]
  have l : rowLE (stateMax A h) (scaleRow (1/4) L) := by
    constructor
    · change h^2/2≤(1/4)*(H^2/2); nlinarith only [hsq]
    · change A*h^3/3≤(1/4)*(A*H^3/3)
      nlinarith only [mul_le_mul_of_nonneg_left hcu ha,mul_nonneg ha (pow_nonneg hH 3)]
  let Z : List (ℚ×RRow) := [(1/2,U),(1/2,U),(1/4,L)]
  have mono : envelope A h 1 b ≤ rationalMarks ((Z.map fun x => scaleRow x.1 x.2)++[]) b := by
    apply mono_coeff (.cons u (.cons u (.cons l .nil)))
    intro z hz
    change z∈[derivMax A h,derivMax A h,stateMax A h] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl |rfl
    · exact deriv_pos _ _ ha hh
    · exact deriv_pos _ _ ha hh
    · exact value_pos _ _ ha hh
  rw [scaled_slots] at mono
  change _ ≤ ((1/2)*((1/2)*((1/4)*1)))*envelope A H 1 b at mono
  exact mono.trans (mul_le_mul_of_nonneg_right (by norm_num) (env_nonnegative ha hH _ _))

theorem state_upper {d : Nat} (hd : 3≤d) (n : Nat) {H : ℚ} (h : (n:ℚ)≤H) :
    rowLE (state d (by omega) n) (stateMax (alpha d) H) := by
  have hn : 0≤(n:ℚ) := by positivity
  have hh : 0≤H := hn.trans h
  have sq := mul_le_mul h h hn hh
  have cu := mul_le_mul sq h hn (by positivity)
  have h2 := cast_choose_pair n
  have h3 := tripleB_upper hd n
  have hA := (alpha_pos hd).le
  constructor
  · change (evenCount d _ 2 n:ℚ)≤H^2/2
    rw [evenCount_pair]
    nlinarith only [h2,sq,hn]
  · change tripleB d _ n ≤ alpha d*H^3/3
    nlinarith only [h3,mul_le_mul_of_nonneg_left cu hA,mul_nonneg hA hn]

theorem deriv_upper {d : Nat} (hd : 3≤d) (n : Nat) {H : ℚ} (h : (n:ℚ)+1≤H) :
    rowLE (deriv d (by omega) n) (derivMax (alpha d) H) := by
  constructor
  · change (n:ℚ)≤H; linarith
  · change tripleU d _ n≤alpha d*H^2
    have sq := mul_le_mul h h (by positivity) (by linarith [show 0≤(n:ℚ) by positivity])
    have upper := (tripleU_bounds hd n).2
    have cmp : (n:ℚ)*(n+2)≤H^2 := by nlinarith only [sq]
    exact upper.trans (by nlinarith only [mul_le_mul_of_nonneg_left cmp (alpha_pos hd).le])

theorem ratio_ternary_or_more {d : Nat} (hd : 3≤d) : beta d ≤ (8/3)*alpha d := by
  by_cases eq : d=3
  · subst d; norm_num [beta,alpha]
  · exact (ratio_bound (by omega)).trans (mul_le_mul_of_nonneg_right (by norm_num) (alpha_pos hd).le)

theorem carry_budget {d : Nat} (hd : 3≤d) (q : Nat) {H : ℚ} (hb : (q:ℚ)+2≤H)
    (tail : List RRow) (ht : ∀ v ∈ tail, PositiveRow v) (b : Nat) :
    rationalMarks (accel d (by omega) q :: state d (by omega) (q+1) :: tail) b ≤
    (8/9)*rationalMarks (derivMax (alpha d) H :: derivMax (alpha d) H :: tail) b := by
  let A := alpha d
  let V := stateMax A H
  let X := derivMax A H
  let W : RRow := (1,(8/3)*A*H)
  have hA : 0≤A := (alpha_pos (by omega)).le
  have hH : 0≤H := by linarith [show 0≤(q:ℚ) by positivity]
  have hq := tripleW_upper (d:=d) (by omega) q
  have hbeta := ratio_ternary_or_more hd
  have acc : rowLE (accel d (by omega) q) W := ⟨le_rfl,hq.trans
    (mul_le_mul hbeta hb (by positivity) (by dsimp [A]; positivity))⟩
  have st : rowLE (state d (by omega) (q+1)) V := state_upper (by omega) _ (by push_cast; linarith)
  have accelPos : PositiveRow (accel d (by omega) q) := ⟨by norm_num [accel], tripleW_nonnegative _ q⟩
  have statePos : PositiveRow (state d (by omega) (q+1)) := by constructor <;> dsimp [state,castRow] <;> positivity
  have hrefl : List.Forall₂ rowLE tail tail := by
    clear ht
    induction tail with
    | nil => exact .nil
    | cons a xs ih => exact .cons ⟨le_rfl,le_rfl⟩ ih
  have mono := mono_coeff (.cons acc (.cons st hrefl))
    (by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact accelPos
        rcases List.mem_cons.mp hz with rfl | hz; exact statePos; exact ht _ hz) b
  apply mono.trans
  rw [expand_two,expand_two,←apply_scale]
  apply apply_le ht
  · dsimp [quad,W,X,V,derivMax,stateMax,accel]
    nlinarith only [sq_nonneg H]
  · dsimp [quad,W,X,V,derivMax,stateMax,accel]
    nlinarith only [mul_nonneg hA (show 0≤H^3 by positivity)]
  · dsimp [quad,W,X,V,derivMax,stateMax,accel]
    nlinarith only [mul_nonneg (sq_nonneg A) (show 0≤H^4 by positivity)]

end Dary.Root.Triple
