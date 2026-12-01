import Dary.RootDilation
import Dary.RootFactorial

namespace Dary.Root.Geometric
open Profile Factorial

def scale (u v : Nat) (a : Row) : Row := (u*a.1,v*a.2)

theorem scale_marks (u v : Nat) (xs : List Row) (b : Nat) :
    marks (xs.map (scale u v)) b = u^(xs.length-b)*v^b*marks xs b := by
  induction xs generalizing b with
  | nil => cases b <;> simp
  | cons r xs ih =>
    cases b with
    | zero => simp only [List.map_cons,marks_cons_zero,List.length_cons,Nat.sub_zero,Nat.pow_zero,
        Nat.mul_one,ih,scale,Nat.pow_succ]; ring1
    | succ b =>
      simp only [List.map_cons,marks_cons_succ,List.length_cons,Nat.succ_sub_succ_eq_sub,ih,scale]
      by_cases h : b<xs.length
      · have hdiff : xs.length-b=(xs.length-(b+1))+1 := by omega
        rw [hdiff,Nat.pow_succ,Nat.pow_succ]
        ring1
      · rw [marks_past xs (b+1) (by omega),show xs.length-b=0 by omega]
        simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.pow_succ]
        ring1

theorem scale_bound (u v : Nat) (xs : List Row) (base : Row) (b : Nat)
    (h : ∀ r ∈ xs, u*r.1≤base.1 ∧ v*r.2≤base.2) :
    u^(xs.length-b)*v^b*marks xs b ≤ marks (List.replicate xs.length base) b := by
  rw [←scale_marks]
  apply marks_monotone
  induction xs with
  | nil => exact .nil
  | cons r xs ih =>
    rw [List.length_cons,List.map_cons,List.replicate_succ]
    exact .cons (h r (by simp)) (ih (fun a ha => h a (by simp [ha])))

def homogeneous (F : Nat → Nat → Nat) (d p b n : Nat) :=
  d.choose b * F p n ^ (d-b) * F (p+1) n ^ b

theorem geometric_power {d p b : Nat} (hp : 1≤p) (hb : b≤d) :
    (d^(p-1))^(d-b) * (d^p)^b = d^(d*p+b-d) := by
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add]
  congr 1
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hb
  subst p; subst d
  simp only [Nat.add_sub_cancel_left,Nat.one_add,Nat.succ_sub_one]
  have eq : (b+z)*(a+1)+b = (b+z)+(a*z+(a+1)*b) := by ring1
  simp only [Nat.succ_eq_add_one,eq,Nat.add_sub_cancel_left]

private theorem from_list {d p b n : Nat} (hd : 2≤d) (hp : 1≤p) (hb : b≤d)
    (ex : ColumnExtremality d hd (evenTree d p hd hp))
    (ex' : ColumnExtremality d hd (evenTree d (p+1) hd (by omega))) (xs : List Nat)
    (len : xs.length=d) (membership : ∀ a∈xs, a ∈ capacities d n) :
    d^(d*p+b-d)*marks (xs.map (Carry.columnState (evenCount d hd) p)) b ≤
      homogeneous (evenCount d hd) d p b n := by
  let C := evenCount d hd
  have h := scale_bound (d^(p-1)) (d^p) (xs.map (Carry.columnState C p)) (C p n,C (p+1) n) b (by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨Dilation.child_growth hd hp ex (membership a ha),by
      simpa [Carry.columnState,C] using Dilation.child_growth hd (by omega : 0<p+1) ex' (membership a ha)⟩)
  simpa only [List.length_map,len,geometric_power hp hb,marks_replicate,homogeneous,C] using h

private theorem single_child {d p b a n : Nat} (hd : 2≤d) (hp : 1≤p) (hb : b≤d)
    (ex : ColumnExtremality d hd (evenTree d p hd hp))
    (ex' : ColumnExtremality d hd (evenTree d (p+1) hd (by omega))) (ha : a∈capacities d n) :
    d^(d*p+b-d)*homogeneous (evenCount d hd) d p b a ≤ homogeneous (evenCount d hd) d p b n := by
  have h := from_list hd hp hb ex ex' (List.replicate d a) (by simp)
    (fun t ht => by have := (List.mem_replicate.mp ht).2; simpa only [this] using ha)
  simpa only [List.map_replicate,Carry.columnState,marks_replicate,homogeneous] using h

/-- The stronger geometric divisor for very wide targets. It relies only on
optimality of the two child patterns. All recursion is on smaller host size. -/
theorem geometric_profile {d p b : Nat} (hd : 2≤d) (hp : 1≤p) (hb : b≤d)
    (ex : ColumnExtremality d hd (evenTree d p hd hp))
    (ex' : ColumnExtremality d hd (evenTree d (p+1) hd (by omega))) (n : Nat) :
    (d^(d*p+b-d)-d) * evenCount d hd (d*p+b) n ≤ homogeneous (evenCount d hd) d p b n := by
  let F := evenCount d hd
  let k := d*p+b
  let L := d^(k-d)
  let H := homogeneous F d p b
  change (L-d)*F k n ≤ H n
  by_cases zero : L≤d
  · simp [Nat.sub_eq_zero_of_le zero]
  have lp : 0<L := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hw : d≤k := by dsimp [k]; have := Nat.mul_le_mul_left d hp; omega
    by_cases un : n<k
    · simp [F,evenCount_past d hd un]
    let xs := capacities d n
    have len : xs.length=d := capacities_length _ _ (by omega)
    have sub (a : Nat) (mem : a ∈ xs) : a<n := by
      by_cases h : d<n
      · exact capacities_strict _ _ hd h mem
      have eq : n=d := by omega
      have hm : a ∈ List.replicate d 1 := by simpa [xs,capacities,eq,Nat.div_self (by omega : 0<d)] using mem
      have := (List.mem_replicate.mp hm).2
      omega
    have each (a : Nat) (mem : a ∈ xs) : (L*(L-d))*F k a ≤ H n := by
      have hi := Nat.mul_le_mul_left L (ih a (sub a mem))
      exact (by simpa only [Nat.mul_assoc] using hi : (L*(L-d))*F k a ≤ L*H a).trans
        (single_child hd hp hb ex ex' mem)
    have inside := mass_le_nat xs (fun a => L*(L-d)*F k a) (fun _ => H n) each
    have scale_sum (u : Nat) (ys : List Nat) : (ys.map (fun a=>u*F k a)).sum=u*(ys.map (F k)).sum := by
      induction ys with
      | nil => simp
      | cons a ys ih => simp [ih,Nat.mul_add]
    rw [scale_sum,mass_const_nat,len] at inside
    let X := marks (xs.map (Carry.columnState F p)) b
    have cross : L*X≤H n := from_list hd hp hb ex ex' xs len (fun _ h=>h)
    have c := Nat.mul_le_mul_left (L-d) cross
    have sum := Nat.add_le_add inside c
    have split : d*H n+(L-d)*H n=L*H n := by rw [←Nat.add_mul,show d+(L-d)=L by omega]
    rw [split] at sum
    have rec := Carry.evenCount_digits hd p b n hb (by omega)
    change F k n = (xs.map (F k)).sum + X at rec
    have sc : L*((L-d)*F k n)≤L*H n := by
      rw [rec]
      calc
        _ = (L*(L-d))*(xs.map (F k)).sum + (L-d)*(L*X) := by ring1
        _ ≤ _ := sum
    exact Nat.le_of_mul_le_mul_left sc lp

theorem factorial_or_geometric {d p b : Nat} (hd : 2≤d) (hp : 1≤p) (hb : b≤d)
    (ex : ColumnExtremality d hd (evenTree d p hd hp))
    (ex' : ColumnExtremality d hd (evenTree d (p+1) hd (by omega))) (n : Nat) :
    max d.factorial (d^(d*p+b-d)-d) * evenCount d hd (d*p+b) n ≤ homogeneous (evenCount d hd) d p b n := by
  rcases le_total d.factorial (d^(d*p+b-d)-d) with h|h
  · rw [max_eq_right h]; exact geometric_profile hd hp hb ex ex' n
  · rw [max_eq_left h]; exact factorial_profile hd hp hb n

end Dary.Root.Geometric
