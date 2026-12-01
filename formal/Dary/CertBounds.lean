import Dary.CertFiniteOrder
import Dary.CertPatchSource

namespace Dary.CertFiniteOrder
open CertNormalized (On)

def normColumn (d j : Nat) := ∀ hd : 2≤d,
  On (CertNormalized.row (profile d j hd) d j) j (CertNormalized.rowStop d j)
def normDegree (d : Nat) := On (normColumn d) (CertNormalized.digitLo d) (d*CertNormalized.digitLo d)
def lowColumn (d p : Nat) := ∀ hd : 2≤d, On (CertLow.row (profile d p hd) d p) p (24*p)
def lowDegree (d : Nat) := On (lowColumn d) 3 (d*CertNormalized.digitLo d)

private theorem norm_bounds {d j s x : Nat} (hs : s < CertNormalized.rowStop d j)
    (hx : x ≤ Terminal.top d j s) : s+1 ≤ limit d j ∧ x+1 ≤ limit d j := by
  have mt := Terminal.top_mono (d:=d) (j:=j) hs.le
  unfold limit
  omega

theorem terminal_full {d j s x : Nat} (hd : 2 ≤ d) (hs : s < CertNormalized.rowStop d j)
    (hx : x ≤ Terminal.top d j s) :
    Terminal.cell (profile d j hd) d j s x = Terminal.cell (Profile.evenCount d hd) d j s x := by
  obtain ⟨sl,xl⟩ := norm_bounds hs hx
  simp only [Terminal.cell,Terminal.growthTest,profile,truncate,
    Nat.min_eq_left sl,Nat.min_eq_left xl,Nat.min_eq_left (show s ≤ limit d j by omega),
    Nat.min_eq_left (show x ≤ limit d j by omega)]

def terminalChoice (F : Nat → Nat → Nat) (d j s x : Nat) : Prop :=
  x < CertNormalized.denseCut d j ∨ (j < s ∧ (CertNormalized.growth F d j s s x ∨
    CertNormalized.payment F d j s s (x+1)))

theorem choice_full {d j s x : Nat} (hd : 2 ≤ d) (hs : s < CertNormalized.rowStop d j)
    (hx : x ≤ Terminal.top d j s) :
    terminalChoice (profile d j hd) d j s x ↔
    terminalChoice (Profile.evenCount d hd) d j s x := by
  obtain ⟨sl,xl⟩ := norm_bounds hs hx
  simp only [terminalChoice,CertNormalized.growth,CertNormalized.payment,CertNormalized.num,
    CertNormalized.den,profile,truncate,Nat.min_eq_left sl,Nat.min_eq_left xl,
    Nat.min_eq_left (show s ≤ limit d j by omega),Nat.min_eq_left (show x ≤ limit d j by omega)]

theorem choice_of_corner {F : Nat → Nat → Nat} {d j s x : Nat} (hd : 2 ≤ d) (sx : s ≤ x)
    (order : CertNormalized.OrderedBand F j) (corner : CertNormalized.corner F d j s x) :
    terminalChoice F d j s x := by
  rcases corner with dense|⟨js,⟨l,h,a,jl,la,ls,sh,ax,g⟩|⟨l,h,a,jl,_,ls,sh,xa,pm⟩⟩
  · exact Or.inl dense
  · exact Or.inr ⟨js, Or.inl (CertNormalized.growth_at_cell order jl la ls sh ax g hd)⟩
  · exact Or.inr ⟨js, Or.inr (CertNormalized.payment_at_cell order jl ls sh sx xa pm)⟩

def lowCell (F : Nat → Nat → Nat) (d p s x : Nat) : Prop :=
  x ≤ CertLow.dense d p ∨ CertLow.growth F d p s s x ∨ CertLow.signed F d p s x ∨ CertLow.allPatch F d p s x

theorem low_full {d p s x : Nat} (hd : 2 ≤ d) (hs : s < 24*p) (hx : x ≤ CertLow.top d p s) :
    lowCell (profile d p hd) d p s x ↔ lowCell (Profile.evenCount d hd) d p s x := by
  have xt := CertLow.top_mono (d:=d) (p:=p) hs.le
  have sn : s+1 ≤ limit d p := by unfold limit; omega
  have xn : x ≤ limit d p := by unfold limit; omega
  have le : x ≤ x*d := by simpa using Nat.mul_le_mul_left x (show 1≤d by omega)
  have caplt : (x+d-1)/d < x+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr
    rw [Nat.add_mul,Nat.one_mul]
    omega
  simp only [lowCell,CertLow.growth,CertLow.signed,CertLow.allPatch,CertLow.patch,CertLow.pair,
    profile,truncate,Nat.min_eq_left sn,Nat.min_eq_left xn,Nat.min_eq_left (show s ≤ limit d p by omega),
    Nat.min_eq_left (show x-1 ≤ limit d p by omega),Nat.min_eq_left (show x-2 ≤ limit d p by omega),
    Nat.min_eq_left (show (x+d-1)/d ≤ limit d p by omega),CertNormalized.On]

end Dary.CertFiniteOrder
