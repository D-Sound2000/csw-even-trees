import Dary.ProfileMultiplicity

namespace Dary.Profile

/-- An evaluator backed by a factorial quotient. Closed kernel reduction takes
at most n multiplications in place of a branching Pascal recursion. -/
def factChoose (n k : Nat) := if k ≤ n then n.factorial/(k.factorial*(n-k).factorial) else 0

theorem factChoose_eq (n k : Nat) : factChoose n k = n.choose k := by
  by_cases h : k ≤ n
  · simp [factChoose,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [factChoose,h,Nat.choose_eq_zero_of_lt (by omega : n < k)]

def convolution (u v : Nat → Nat) : Nat → Nat
  | 0 => u 0*v 0
  | n+1 => u 0*v (n+1) + convolution (fun i => u (i+1)) v n

private theorem convolution_zero_left (u : Nat → Nat) (b : Nat) :
    convolution (fun _ => 0) u b=0 := by
  induction b with
  | zero => simp [convolution]
  | succ b ih => simp [convolution,ih]

private theorem convolution_linear (u v w : Nat → Nat) (a b k : Nat) :
    convolution (fun i => a*u i+b*v i) w k =
      a*convolution u w k+b*convolution v w k := by
  induction k generalizing u v with
  | zero => simp [convolution]; ring1
  | succ k ih =>
    simp only [convolution]
    rw [show (fun i => a*u (i+1)+b*v (i+1)) =
        (fun i => a*(fun j => u (j+1)) i + b*(fun j => v (j+1)) i) by rfl,ih]
    ring1

def shift (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => u i

theorem marks_append_convolution (xs ys : List (Nat × Nat)) (b : Nat) :
    marks (xs++ys) b = convolution (marks xs) (marks ys) b := by
  induction xs generalizing b with
  | nil =>
    cases b with
    | zero => simp [convolution]
    | succ b =>
      simp only [List.nil_append,convolution,marks_nil_zero,marks_nil_succ,
        Nat.one_mul,convolution_zero_left,Nat.add_zero]
  | cons a xs ih =>
    have split : marks (a::xs) = fun i => a.1*marks xs i + a.2*shift (marks xs) i := by
      funext i
      cases i <;> simp [shift]
    rw [split,convolution_linear]
    cases b with
    | zero =>
      rw [List.cons_append,marks_cons_zero,ih 0]
      simp [convolution,shift]
    | succ b => simp only [List.cons_append,marks_cons_succ,convolution,shift,Nat.zero_mul,Nat.zero_add]
                rw [ih (b+1),ih b]
                rfl

def groupWeight (m a b i : Nat) := factChoose m i*a^(m-i)*b^i

theorem marks_two_groups (l r a b c h k : Nat) :
    marks (List.replicate l (a,b)++List.replicate r (c,h)) k =
      convolution (groupWeight l a b) (groupWeight r c h) k := by
  rw [marks_append_convolution]
  have H (m u v : Nat) : marks (List.replicate m (u,v)) = groupWeight m u v := by
    funext i
    simp [groupWeight,factChoose_eq,marks_replicate]
  rw [H,H]

end Dary.Profile
