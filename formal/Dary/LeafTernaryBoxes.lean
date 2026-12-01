import Dary.LeafTernaryCover

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.Carry Dary.CertNormalized Dary.Root.DirectLow

abbrev NRow := Nat×Nat

def quadLE (x y : Quad) := x.c0≤y.c0 ∧ x.c1≤y.c1 ∧ x.c2≤y.c2

def capsLE (x y : NRow) := x.1≤y.1 ∧ x.2≤y.2

def addQ (x y : Quad) : Quad := ⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩

def addR (x y : NRow) : NRow := (x.1+y.1,x.2+y.2)

private theorem quad_mono {a a' b b' : NRow} (l : capsLE a a') (r : capsLE b b') :
    quadLE (quadratic a b) (quadratic a' b') :=
  ⟨Nat.mul_le_mul l.1 r.1, Nat.add_le_add (Nat.mul_le_mul l.1 r.2) (Nat.mul_le_mul l.2 r.1),Nat.mul_le_mul l.2 r.2⟩

def incRow (F : Nat→Nat→Nat) (p n : Nat) : NRow := (increment F p n,increment F (p+1) n)

def boxFloor (uA fL fB uH : NRow) (D : Quad) :=
  quadLE (addQ D (quadratic fB uH)) (quadratic uA fL)

instance (uA fL fB uH : NRow) (D : Quad) : Decidable (boxFloor uA fL fB uH D) := by
  unfold boxFloor quadLE; infer_instance

def boxPay (D : Quad) (r : NRow) (b lo hi : Nat) : Prop := hi≤lo+minimumGain D 1 r b

instance (D : Quad) (r : NRow) (b lo hi : Nat) : Decidable (boxPay D r b lo hi) := Nat.decLe _ _

def rectangleNumbers (F : Nat→Nat→Nat) (p a A l h : Nat) (D : Quad) : Prop :=
  boxFloor (incRow F p a) (Dary.CertLow.pair F p (l-1)) (Dary.CertLow.pair F p A)
    (incRow F p (h-1)) D ∧
  On (fun b=>boxPay D (Dary.CertLow.pair F p a) b (increment F (3*p+b) a) (increment F (3*p+b) (h-1))) 0 3

private theorem floor_works {s x : Nat} (D : Quad) (R U : Nat→NRow)
    (gap : 0<x) (step : ∀ n,R (n+1)=addR (R n) (U n))
    (loc : boxFloor (U s) (R (x-1)) (R s) (U (x-1)) D) :
    quadLE (addQ D (quadratic (R s) (R x))) (quadratic (R (s+1)) (R (x-1))) := by
  rw [step s,show R x=addR (R (x-1)) (U (x-1)) by simpa only [show x-1+1=x by omega] using step (x-1)]
  obtain ⟨h0,h1,h2⟩ := loc
  dsimp only [quadLE,addQ,quadratic,addR] at *
  constructor
  · nlinarith only [h0]
  constructor
  · nlinarith only [h1]
  · nlinarith only [h2]

theorem rectangle_works {p a A l h s x : Nat} (D : Quad) (al : a≤s) (ah : s≤A)
    (xl : l≤x) (xh : x≤h) (gap : s+2≤x) (cert : rectangleNumbers (evenCount 3 (by decide)) p a A l h D) :
    On (Dary.CertLow.patch (evenCount 3 (by decide)) 3 p s x) 0 3 := by
  let F:=evenCount 3 (by decide)
  let R:=Dary.CertLow.pair F p
  let U:=incRow F p
  have fm {u v : Nat} (uv : u≤v) : capsLE (R u) (R v) :=
    ⟨evenCount_mono (by decide : 2≤3) _ uv,evenCount_mono (by decide : 2≤3) _ uv⟩
  have um {u v : Nat} (uv : u≤v) : capsLE (U u) (U v) :=
    ⟨evenCount_increment_mono (by decide : 2≤3) _ uv,evenCount_increment_mono (by decide : 2≤3) _ uv⟩
  have flip := quad_mono (fm ah) (um (show x-1≤h-1 by omega))
  have up := quad_mono (um al) (fm (show l-1≤x-1 by omega))
  have ar : boxFloor (U a) (R (l-1)) (R A) (U (h-1)) D := cert.1
  have loc : boxFloor (U s) (R (x-1)) (R s) (U (x-1)) D := by
    obtain ⟨a0,a1,a2⟩ := ar
    exact ⟨(Nat.add_le_add_left flip.1 _).trans (a0.trans up.1),
      (Nat.add_le_add_left flip.2.1 _).trans (a1.trans up.2.1),
      (Nat.add_le_add_left flip.2.2 _).trans (a2.trans up.2.2)⟩
  have step (n : Nat) : R (n+1)=addR (R n) (U n) := by
    ext <;> dsimp [R,U,addR,Dary.CertLow.pair,incRow,F] <;> exact (telescoped_increment (by decide : 2≤3) _ _).symm
  have fl:=floor_works D R U (by omega : 0<x) step loc
  let newD:=naturalDelta (R s) (R x) (R (s+1)) (R (x-1))
  have dcmp : quadLE D newD := by
    obtain ⟨h0,h1,h2⟩ := fl
    dsimp only [addQ] at h0 h1 h2
    dsimp only [newD,quadLE,naturalDelta]; omega
  intro b blo bhi
  let k:=3*p+b
  have pays : increment F k (h-1) ≤ increment F k a+minimumGain D 1 (R a) b := cert.2 b blo bhi
  have pLo := evenCount_increment_mono (by decide : 2≤3) k al
  have pHi := evenCount_increment_mono (by decide : 2≤3) k (show x-1≤h-1 by omega)
  have ss := telescoped_increment (by decide : 2≤3) k s
  have xx := telescoped_increment (by decide : 2≤3) k (x-1)
  rw [show x-1+1=x by omega] at xx
  have ref : minimumGain D 1 (R a) b≤minimumGain newD 1 (R s) b := by
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;>
      simp [minimumGain,gain] <;>
      first | exact Nat.mul_le_mul dcmp.1 (fm al).1
            | exact Nat.add_le_add (Nat.mul_le_mul dcmp.1 (fm al).2) (Nat.mul_le_mul dcmp.2.1 (fm al).1)
            | exact Nat.add_le_add (Nat.mul_le_mul dcmp.2.1 (fm al).2) (Nat.mul_le_mul dcmp.2.2 (fm al).1)
  obtain ⟨h0,h1,h2⟩ := fl
  dsimp only [addQ] at h0 h1 h2
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ F k s+F k x ≤ F k (s+1)+F k (x-1)+minimumGain newD 1 (R s) b
  dsimp only [F] at pays ref ⊢
  exact ⟨(Nat.le_add_left _ _).trans h0,(Nat.le_add_left _ _).trans h1,(Nat.le_add_left _ _).trans h2,by omega⟩

def board (p a A l h : Nat) : Prop :=
  ∀ s, a≤s → s≤A → ∀ x, l≤x → x≤h → s+2≤x → x≤top p s →
    good (evenCount 3 (by decide)) p s x

theorem no_board {p a A l h : Nat} (off : top p A<l ∨ h<a+2) : board p a A l h := by
  intro s sa sA x xl xh gap near
  have z := top_mono p sA
  omega

theorem split_s {p a A l h m : Nat} (left : board p a m l h) (right : board p (m+1) A l h) :
    board p a A l h := by
  intro s sa sA x xl xh gap near
  by_cases H : s≤m
  · exact left s sa H x xl xh gap near
  · exact right s (by omega) sA x xl xh gap near

theorem split_x {p a A l h m : Nat} (left : board p a A l m) (right : board p a A (m+1) h) :
    board p a A l h := by
  intro s sa sA x xl xh gap near
  by_cases H : x≤m
  · exact left s sa sA x xl H gap near
  · exact right s sa sA x (by omega) xh gap near

theorem mass_board {p a A l h : Nat} (pa : p+1≤a) (ca : (h+1)/3≤a)
    (check : massAt (evenCount 3 (by decide)) p a h) : board p a A l h := by
  intro s sa _ x _ xh _ _
  exact Or.inl ⟨a,h,pa,sa,xh,ca,check⟩

theorem numeric_board {p a A l h : Nat} (D : Quad)
    (checked : rectangleNumbers (evenCount 3 (by decide)) p a A l h D) : board p a A l h := by
  intro s sa sA x xl xh gap _
  exact Or.inr (rectangle_works D sa sA xl xh gap checked)

theorem amount {F : Nat→Nat→Nat} {i n x y : Nat} (h : F i n=x) (e : F i (n+1)=y) :
    increment F i n=y-x := by rw [increment,e,h]

theorem packed {F : Nat→Nat→Nat} {p n a b : Nat} (h : F p n=a) (e : F (p+1) n=b) :
    Dary.CertLow.pair F p n=(a,b) := by simp [Dary.CertLow.pair,h,e]

theorem packed_inc {F : Nat→Nat→Nat} {p n a b : Nat}
    (h : increment F p n=a) (e : increment F (p+1) n=b) : incRow F p n=(a,b) := by
  simp [incRow,h,e]

end Dary.Root.TernaryEndpoint
