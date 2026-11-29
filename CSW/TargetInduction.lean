import CSW.HostInduction

namespace CSW.Exchange
open CSW

private theorem three_mul (x : Nat) : 3*x = x+x+x := by omega
private theorem six_mul (x : Nat) : 6*x = x+x+x+x+x+x := by omega

local macro "expand_moment" : tactic =>
  `(tactic| (simp only [six_mul, three_mul, Nat.two_mul, Nat.add_mul, Nat.mul_add] <;> ac_rfl))

/-- The second and third powers of the number of leaves partition ordered
tuples by the number of distinct entries. These identities characterize
the two- and three-pattern counts without division or field assumptions. -/
theorem count_moments (T : Tree) :
    (2 * count 2 T + leaves T = leaves T * leaves T) ∧
    (6 * count 3 T + 6 * count 2 T + leaves T = leaves T * leaves T * leaves T) := by
  induction T with
  | leaf => simp [count_leaf_host, leaves]
  | fork L R ihL ihR =>
    let a := leaves L
    let b := leaves R
    let x := count 2 L
    let y := count 2 R
    let u := count 3 L
    let v := count 3 R
    have hl₂ : 2*x + a = a*a := ihL.1
    have hr₂ : 2*y + b = b*b := ihR.1
    have hl₃ : 6*u + 6*x + a = a*a*a := ihL.2
    have hr₃ : 6*v + 6*y + b = b*b*b := ihR.2
    have eq₂ : count 2 (.fork L R) = x+y+a*b := by
      simpa only [count_one] using count_fork_even 1 (by decide) L R
    have eq₃ : count 3 (.fork L R) = u+v+a*y+x*b := by
      simpa only [count_one] using count_fork_odd 1 (by decide) L R
    rw [eq₂, eq₃]
    change (2*(x+y+a*b) + (a+b) = (a+b)*(a+b)) ∧
      (6*(u+v+a*y+x*b) + 6*(x+y+a*b) + (a+b) = (a+b)*(a+b)*(a+b))
    constructor
    · calc
        2*(x+y+a*b) + (a+b) = (2*x+a) + (2*y+b) + (a*b+a*b) := by omega
        _ = _ := by rw [hl₂, hr₂]; expand_moment
    · calc
        6*(u+v+a*y+x*b) + 6*(x+y+a*b) + (a+b) =
            (6*u+6*x+a) + (6*v+6*y+b) + 3*((2*x+a)*b + a*(2*y+b)) := by
              expand_moment
        _ = _ := by rw [hl₃, hr₃, hl₂, hr₂]; expand_moment

theorem count_small_eq {L R : Tree} (sz : leaves L = leaves R)
    {k : Nat} (hk : 1 ≤ k) (small : k ≤ 3) : count k L = count k R := by
  rcases count_moments L with ⟨l₂, l₃⟩
  rcases count_moments R with ⟨r₂, r₃⟩
  rw [sz] at l₂ l₃
  have cases3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases3 with rfl | rfl | rfl
  · simpa only [count_one] using sz
  · omega
  · omega

theorem optimal_small {k : Nat} (hk : 1 ≤ k) (small : k ≤ 3) : Optimal k := by
  intro T
  rw [← profile_even (leaves T) (leaves_pos T)]
  apply Nat.le_of_eq
  apply count_small_eq _ hk small
  exact (leaves_evenTree _ _).symm

/-- When smaller-pattern extremality is available, joining additional leaves
to an optimum host proves monotonicity directly. -/
theorem table_mono_of_optimal {s u v : Nat} (opt : Optimal s) (hu : 1 ≤ u) (huv : u ≤ v) :
    table u s ≤ table v s := by
  by_cases h : u = v
  · subst v; exact Nat.le_refl _
  have sum : u+(v-u) = v := by omega
  have bound := balanced_children (s := s) hu (by omega : 1 ≤ v-u) (by
    intro T hT
    rw [← hT]
    exact opt T)
  calc
    table u s ≤ join (table u) (table (v-u)) s := by unfold join; omega
    _ ≤ table (u+(v-u)) s := bound
    _ = _ := by rw [sum]

/-- Nonnegative minors on positive host rows, up to column H inclusive.
Entries below the support are allowed to be zero. -/
def NonnegativeMinors (H : Nat) : Prop :=
  ∀ i h u v, 1 ≤ i → i ≤ h → h ≤ H → 1 ≤ u → u ≤ v →
    F h u * F i v ≤ F i u * F h v

theorem optimal_of_minors {k : Nat} (hk : 4 ≤ k)
    (smaller : ∀ s, 1 ≤ s → s ≤ hi k → Optimal s)
    (minors : NonnegativeMinors (hi k)) : Optimal k := by
  have hl : 1 ≤ lo k := by unfold lo; omega
  have hle : lo k ≤ hi k := by unfold lo hi; omega
  apply optimal_of_compatible hk (smaller _ hl hle) (smaller _ (by omega) (by omega))
  intro u v hu huv
  constructor
  · intro s hs hsH
    exact table_mono_of_optimal (smaller s hs hsH) hu huv
  · intro i h hi' ih hH
    exact minors i h u v hi' ih hH hu huv

/-- Outer strong induction. The remaining input asks only for balanced-host
arithmetic inequalities derived from strictly smaller-target extremality. -/
theorem conjecture_of_minor_step
    (step : ∀ k, 4 ≤ k →
      (∀ s, 1 ≤ s → s ≤ hi k → Optimal s) → NonnegativeMinors (hi k)) :
    CSWConjecture1 := by
  have all : ∀ k, 1 ≤ k → Optimal k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases small : k ≤ 3
      · exact optimal_small hk small
      · have hk₄ : 4 ≤ k := by omega
        have lower : ∀ s, 1 ≤ s → s ≤ hi k → Optimal s := by
          intro s hs sh
          apply ih s _ hs
          unfold hi at sh
          omega
        exact optimal_of_minors hk₄ lower (step k hk₄ lower)
  apply source_iff_count.mpr
  intro k T hk _
  exact all k hk T

#print axioms count_moments
#print axioms optimal_of_minors
#print axioms conjecture_of_minor_step

end CSW.Exchange
