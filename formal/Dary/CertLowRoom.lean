import Dary.CertLow

namespace Dary.CertLow.Room
open CertNormalized (On)

/-- A scalar bound for all unchanged root factors. In combination with the
three-slot source inequality it avoids a residue-dependent orientation. -/
def values (d p B fL gL fB gB fCap fPrev : Nat) : Prop :=
  let den := gL*fB
  let num := gB*fL
  0<gL ∧ num≤2*den ∧ (B<d*p ∨
    4*den*fCap^(d-2)*fPrev ≤ (2*den-num)*fL^(d-1))

instance (d p B fL gL fB gB fCap fPrev : Nat) :
    Decidable (values d p B fL gL fB gB fCap fPrev) := by unfold values; infer_instance

def strong (F : Nat → Nat → Nat) (d p l B : Nat) : Prop :=
  values d p B (F p l) (F (p+1) l) (F p B) (F (p+1) B)
    (F p ((B+d-1)/d)) (F p (B-2))

def interior (F : Nat → Nat → Nat) (d p l h x : Nat) : Prop :=
  (∃ B, x ≤ B ∧ strong F d p l B) ∨ (l=h ∧ allPatch F d p l x)

theorem signedSegment {F : Nat → Nat → Nat} {d p l h lo hi : Nat}
    (cert : strong F d p l hi) : On (interior F d p l h) lo (hi+1) := by
  intro x _ bound
  exact Or.inl ⟨hi, by omega, cert⟩

theorem patchSingleton {F : Nat → Nat → Nat} {d p l x : Nat} (cert : allPatch F d p l x) :
    On (interior F d p l l) x (x+1) :=
  Dary.CertNormalized.single (Or.inr ⟨rfl, cert⟩)

theorem empty {P : Nat → Prop} {lo hi : Nat} (h : hi ≤ lo) : On P lo hi := by
  intro n ln nh
  omega

def corner (F : Nat → Nat → Nat) (d p s x : Nat) : Prop :=
  x ≤ dense d p ∨
  (∃ l h a, p ≤ l ∧ l ≤ s ∧ s ≤ h ∧ l+2 ≤ a ∧ a ≤ x ∧ growth F d p l h a) ∨
  (∃ l B, p ≤ l ∧ l ≤ s ∧ x ≤ B ∧ strong F d p l B) ∨ allPatch F d p s x

def row (F : Nat → Nat → Nat) (d p s : Nat) :=
  ∀ x, s+2 ≤ x → x ≤ top d p s → corner F d p s x

theorem coverRows {F : Nat → Nat → Nat} {d p l h a : Nat}
    (start : p ≤ l) (right : top d p h < a ∨ (l+2 ≤ a ∧ growth F d p l h a))
    (mid : On (interior F d p l h) (max (l+2) (dense d p+1)) a) :
    On (row F d p) l (h+1) := by
  intro s ls sh x sx xt
  by_cases cheap : x ≤ dense d p
  · exact Or.inl cheap
  right
  have sh' : s ≤ h := by omega
  have ht := top_mono (d:=d) (p:=p) sh'
  by_cases ax : a ≤ x
  · rcases right with no|⟨sep,g⟩
    · omega
    · exact Or.inl ⟨l,h,a,start,ls,sh',sep,ax,g⟩
  right
  rcases mid x (by omega) (by omega) with ⟨B,xB,good⟩|⟨lh,patch⟩
  · exact Or.inl ⟨l,B,start,ls,xB,good⟩
  · have eq : s=l := by omega
    exact Or.inr (eq ▸ patch)

def column (d p : Nat) : Prop :=
  ∀ hd : 2 ≤ d, On (row (Dary.Profile.evenCount d hd) d p) p (24*p)

def degree (d : Nat) := On (column d) 3 (d*Dary.CertNormalized.digitLo d)

end Dary.CertLow.Room
