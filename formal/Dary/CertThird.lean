import Dary.CertConvolution
import Dary.CertLow
import Dary.CarryConvex

namespace Dary.CertThird
open Dary.Profile Dary.Root.DirectLow
open Dary.CertNormalized (On)

/-- One numerical comparison of the two moving rows. The floors are shared
by all x in a certified interval. -/
def floorValues (oldS oldX newS newX : Nat × Nat) (D : Quad) : Prop :=
  (quadratic oldS oldX).c0 + D.c0 ≤ (quadratic newS newX).c0 ∧
  (quadratic oldS oldX).c1 + D.c1 ≤ (quadratic newS newX).c1 ∧
  (quadratic oldS oldX).c2 + D.c2 ≤ (quadratic newS newX).c2

instance (a b c e : Nat × Nat) (D : Quad) : Decidable (floorValues a b c e D) := by
  unfold floorValues; infer_instance

def floors (F : Nat → Nat → Nat) (s x : Nat) (D : Quad) : Prop :=
  floorValues (CertLow.pair F 2 s) (CertLow.pair F 2 x) (CertLow.pair F 2 (s+1))
    (CertLow.pair F 2 (x-1)) D

def fastGain (D : Quad) (m : Nat) (z : Nat × Nat) (b : Nat) :=
  gain D (groupWeight m z.1 z.2) b

theorem fastGain_eq (D : Quad) (m : Nat) (z : Nat × Nat) (b : Nat) :
    fastGain D m z b = minimumGain D m z b := by
  have h : groupWeight m z.1 z.2 = (fun i => m.choose i*z.1^(m-i)*z.2^i) := by
    funext i; simp [groupWeight,factChoose_eq]
  simp only [fastGain,minimumGain,h]

def payValues (d b : Nat) (D : Quad) (base : Nat × Nat) (ws wx ns nx : Nat) :=
  ws+wx ≤ ns+nx+fastGain D (d-2) base b

instance (d b : Nat) (D : Quad) (z : Nat × Nat) (ws wx ns nx : Nat) :
    Decidable (payValues d b D z ws wx ns nx) := Nat.decLe _ _

def pays (F : Nat → Nat → Nat) (d s hi : Nat) (D : Quad) (b : Nat) : Prop :=
  let k := d*2+b
  payValues d b D (CertLow.pair F 2 s) (F k s) (F k hi) (F k (s+1)) (F k (hi-1))

theorem floors_from_values {F : Nat → Nat → Nat} {s x : Nat} {D : Quad}
    {a b c f g h i j : Nat}
    (ha : F 2 s=a) (hb : F 3 s=b) (hc : F 2 x=c) (hf : F 3 x=f)
    (hg : F 2 (s+1)=g) (hh : F 3 (s+1)=h) (hi : F 2 (x-1)=i) (hj : F 3 (x-1)=j)
    (arith : floorValues (a,b) (c,f) (g,h) (i,j) D) : floors F s x D := by
  simpa only [floors,CertLow.pair,ha,hb,hc,hf,hg,hh,hi,hj] using arith

theorem pays_from_values {F : Nat → Nat → Nat} {d s x b : Nat} {D : Quad}
    {f g ws wx ns nx : Nat} (hf : F 2 s=f) (hg : F 3 s=g)
    (a : F (d*2+b) s=ws) (c : F (d*2+b) x=wx) (e : F (d*2+b) (s+1)=ns)
    (h : F (d*2+b) (x-1)=nx)
    (arith : payValues d b D (f,g) ws wx ns nx) : pays F d s x D b := by
  simpa only [pays,CertLow.pair,hf,hg,a,c,e,h] using arith

private theorem left_gain_mono (D E : Quad) (m : Nat) (z : Nat × Nat) (b : Nat)
    (a : D.c0 ≤ E.c0) (c : D.c1 ≤ E.c1) (e : D.c2 ≤ E.c2) :
    minimumGain D m z b ≤ minimumGain E m z b := by
  rcases b with _ | (_ | k)
  · exact Nat.mul_le_mul_right _ a
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ c)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ c))
      (Nat.mul_le_mul_right _ e)

def cell (d s x : Nat) : Prop :=
  ∀ hd : 2 ≤ d, On (CertLow.patch (evenCount d hd) d 2 s x) 1 (d+1)

theorem rectangle {d s lo hi : Nat} (D : Quad) (dlo : 2 ≤ d) (sx : s+2 ≤ lo)
    (pairs : On (fun x => floors (evenCount d dlo) s x D) lo (hi+1))
    (residues : On (pays (evenCount d dlo) d s hi D) 1 (min d (hi-2*d)+1)) :
    On (cell d s) lo (hi+1) := by
  intro x lx xh hd b b1 bd
  let F := evenCount d hd
  let oldS := CertLow.pair F 2 s
  let oldX := CertLow.pair F 2 x
  let newS := CertLow.pair F 2 (s+1)
  let newX := CertLow.pair F 2 (x-1)
  let D' := naturalDelta oldS oldX newS newX
  have fl : floorValues oldS oldX newS newX D := pairs x lx xh
  obtain ⟨f0,f1,f2⟩ := fl
  change (quadratic oldS oldX).c0 ≤ (quadratic newS newX).c0 ∧
    (quadratic oldS oldX).c1 ≤ (quadratic newS newX).c1 ∧
    (quadratic oldS oldX).c2 ≤ (quadratic newS newX).c2 ∧
    F (d*2+b) s+F (d*2+b) x ≤ F (d*2+b) (s+1)+F (d*2+b) (x-1)+minimumGain D' (d-2) oldS b
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases supported : d*2+b ≤ hi
  · have pay := residues b b1 (by omega)
    change F (d*2+b) s + F (d*2+b) hi ≤ F (d*2+b) (s+1) +
      F (d*2+b) (hi-1) + fastGain D (d-2) oldS b at pay
    rw [fastGain_eq] at pay
    have low := left_gain_mono D D' (d-2) oldS b (by dsimp [D',naturalDelta];omega)
      (by dsimp [D',naturalDelta];omega) (by dsimp [D',naturalDelta];omega)
    have mono := Carry.evenCount_increment_mono hd (d*2+b) (show x-1≤hi-1 by omega)
    unfold Carry.increment at mono
    rw [show x-1+1=x by omega,show hi-1+1=hi by omega] at mono
    have h1 := Carry.evenCount_mono hd (d*2+b) (show x-1 ≤ x by omega)
    have h2 := Carry.evenCount_mono hd (d*2+b) (show hi-1 ≤ hi by omega)
    change F (d*2+b) (x-1) ≤ F (d*2+b) x at h1
    change F (d*2+b) (hi-1) ≤ F (d*2+b) hi at h2
    change F (d*2+b) x - F (d*2+b) (x-1) ≤ F (d*2+b) hi-F (d*2+b) (hi-1) at mono
    omega
  · have zero1 : F (d*2+b) s=0 := evenCount_past d hd (by omega)
    have zero2 : F (d*2+b) x=0 := evenCount_past d hd (by omega)
    simp [zero1,zero2]

def row (d s : Nat) := On (cell d s) (max (d+1) (s+2)) (2*s+4)
def degree (d : Nat) := On (row d) 2 30

theorem empty_row {d s : Nat} (h : 2*s+4 ≤ max (d+1) (s+2)) : row d s :=
  CertLow.empty h

/-- Convert any certified cell to the numerical root comparison for every
configuration of the untouched branch sizes, including b=d. -/
theorem numerical {d b s x : Nat} (hd : 2 ≤ d) (hb : 1 ≤ b) (bd : b ≤ d) (mid : List Nat)
    (len : mid.length+2=d) (min : ∀ v ∈ mid, s ≤ v) (cert : cell d s x) :
    let F := evenCount d hd
    let r := CertLow.pair F 2
    let k := 2*d+b
    F k s + F k x + marks (r s :: r x :: mid.map r) b ≤
    F k (s+1) + F k (x-1) + marks (r (s+1) :: r (x-1) :: mid.map r) b := by
  dsimp only
  let F := evenCount d hd
  let r := CertLow.pair F 2
  let D := naturalDelta (r s) (r x) (r (s+1)) (r (x-1))
  have checked := cert hd b hb (by omega)
  rcases checked with ⟨a,c,e,pay⟩
  have add : Adds (r s) (r x) (r (s+1)) (r (x-1)) D := adds_of_nonnegative _ _ _ _ a c e
  have cross := two_factor_gain add (mid.map r) b
  have lower := minimum_le_gain D (r s) (mid.map r) (by
    intro z hz
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hz
    exact ⟨Carry.evenCount_mono hd 2 (min _ vm),Carry.evenCount_mono hd 3 (min _ vm)⟩) b
  rw [List.length_map,show mid.length = d-2 by omega] at lower
  change F (d*2+b) s+F (d*2+b) x ≤ F (d*2+b) (s+1)+F (d*2+b) (x-1)+minimumGain D (d-2) (r s) b at pay
  rw [Nat.mul_comm d 2] at pay
  change F _ s+F _ x+marks (r s::r x::mid.map r) b ≤ F _ (s+1)+F _ (x-1)+marks (r (s+1)::r (x-1)::mid.map r) b
  omega

end Dary.CertThird
