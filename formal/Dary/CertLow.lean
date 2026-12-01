import Dary.CertNormalized
import Dary.RootDirectLow

namespace Dary.CertLow
open Dary.CertNormalized (On)
open Dary.Root.DirectLow

def top (d p s : Nat) := ((d-1)*(p+1)*(s+p)-1)/((d-1)*p-1)
def dense (d p : Nat) := min (d*p-1) ((max d 6*(p+1)+1)/2)

theorem top_mono {d p s h : Nat} (sh : s ≤ h) : top d p s ≤ top d p h := by
  unfold top
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _)

def growthValues (y small smallNext upperPrev upper : Nat) :=
  (y+1)*small*upper ≤ y*smallNext*upperPrev

def growth (F : Nat → Nat → Nat) (d p l h a : Nat) : Prop :=
  growthValues ((d-1)*l) (F p h) (F p (h+1)) (F (p+1) (a-1)) (F (p+1) a)

def signedValues (d p B fL gL fB gB fCap gPrev : Nat) : Prop :=
  let u := d/2
  let v := d-1-u
  let denom := v*gL*fB
  let total := (u+v)*gL*fB
  let spent := u*gB*fL
  0 < gL ∧ spent ≤ total ∧ (B < d*p ∨ fCap=0 ∨
    denom*fCap^(d-2)*gPrev ≤ (total-spent)*fL^(d-2)*gL)

def signed (F : Nat → Nat → Nat) (d p l B : Nat) : Prop :=
  signedValues d p B (F p l) (F (p+1) l) (F p B) (F (p+1) B)
    (F p ((B+d-1)/d)) (F (p+1) (B-2))

def pair (F : Nat → Nat → Nat) (p n : Nat) := (F p n, F (p+1) n)

def patchValues (d b : Nat) (old₁ old₂ new₁ new₂ : Nat × Nat)
    (left right leftNext rightPrev : Nat) : Prop :=
  let before := quadratic old₁ old₂
  let after := quadratic new₁ new₂
  before.c0 ≤ after.c0 ∧ before.c1 ≤ after.c1 ∧ before.c2 ≤ after.c2 ∧
    left+right ≤ leftNext+rightPrev + minimumGain (naturalDelta old₁ old₂ new₁ new₂) (d-2) old₁ b

def patch (F : Nat → Nat → Nat) (d p s x b : Nat) : Prop :=
  patchValues d b (pair F p s) (pair F p x) (pair F p (s+1)) (pair F p (x-1))
    (F (d*p+b) s) (F (d*p+b) x) (F (d*p+b) (s+1)) (F (d*p+b) (x-1))

instance (y a b c d : Nat) : Decidable (growthValues y a b c d) := by
  unfold growthValues; infer_instance

instance (d p B fL gL fB gB fCap gPrev : Nat) :
    Decidable (signedValues d p B fL gL fB gB fCap gPrev) := by
  unfold signedValues; infer_instance

instance (d b : Nat) (a c e f : Nat × Nat) (k l m n : Nat) :
    Decidable (patchValues d b a c e f k l m n) := by
  unfold patchValues; infer_instance

def allPatch (F : Nat → Nat → Nat) (d p s x : Nat) := On (patch F d p s x) 0 d

def interior (F : Nat → Nat → Nat) (d p l h x : Nat) : Prop :=
  (∃ B, x ≤ B ∧ signed F d p l B) ∨ (l=h ∧ allPatch F d p l x)

theorem signedSegment {F : Nat → Nat → Nat} {d p l h lo hi : Nat}
    (cert : signed F d p l hi) : On (interior F d p l h) lo (hi+1) := by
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
  (∃ l B, p ≤ l ∧ l ≤ s ∧ x ≤ B ∧ signed F d p l B) ∨ allPatch F d p s x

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

end Dary.CertLow
