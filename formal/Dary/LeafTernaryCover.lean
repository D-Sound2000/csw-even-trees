import Dary.LeafTernaryEndpoint

namespace Dary.Root.TernaryEndpoint
open Dary.Profile Dary.CertNormalized

def good (F : Nat→Nat→Nat) (p s x : Nat) : Prop :=
  (∃ a z, p+1≤a ∧ a≤s ∧ x≤z ∧ (z+1)/3≤a ∧ massAt F p a z) ∨
  On (Dary.CertLow.patch F 3 p s x) 0 3

def row (F : Nat→Nat→Nat) (p s : Nat) := On (good F p s) (s+2) (top p s+1)

theorem mass_between {F : Nat→Nat→Nat} {p a z s l h : Nat} (pa : p+1≤a) (as' : a≤s)
    (hz : h≤z+1) (cap : (z+1)/3≤a) (num : massAt F p a z) : On (good F p s) l h := by
  intro x _ hx
  exact Or.inl ⟨a,z,pa,as',by omega,cap,num⟩

theorem mass_rows {F : Nat→Nat→Nat} {p a h z : Nat} (pa : p+1≤a)
    (stop : top p h≤z) (cap : (z+1)/3≤a) (num : massAt F p a z) : On (row F p) a (h+1) := by
  intro s lo hi
  exact mass_between pa lo (Nat.add_le_add_right ((top_mono p (by omega : s≤h)).trans stop) 1) cap num

theorem mass_values {F : Nat→Nat→Nat} {p a z f₀ g₀ f₁ g₁ f₂ f₃ : Nat}
    (x₀ : F p a=f₀) (y₀ : F (p+1) a=g₀) (x₁ : F p z=f₁) (y₁ : F (p+1) z=g₁)
    (h₂ : F p (z-2)=f₂) (h₃ : F p ((z+1)/3)=f₃) (num : massValues f₀ g₀ f₁ g₁ f₂ f₃) : massAt F p a z := by
  simpa only [massAt,x₀,y₀,x₁,y₁,h₂,h₃] using num

theorem patch_values {F : Nat→Nat→Nat} {p s x b a c e g i j l m o q t y : Nat}
    (s₀:F p s=a) (s₁:F (p+1) s=c) (x₀:F p x=e) (x₁:F (p+1) x=g)
    (u₀:F p (s+1)=i) (u₁:F (p+1) (s+1)=j) (v₀:F p (x-1)=l) (v₁:F (p+1) (x-1)=m)
    (o₀:F (3*p+b) s=o) (o₁:F (3*p+b) x=q) (n₀:F (3*p+b) (s+1)=t) (n₁:F (3*p+b) (x-1)=y)
    (num : Dary.CertLow.patchValues 3 b (a,c) (e,g) (i,j) (l,m) o q t y) :
    Dary.CertLow.patch F 3 p s x b := by
  simpa only [Dary.CertLow.patch,Dary.CertLow.pair,s₀,s₁,x₀,x₁,u₀,u₁,v₀,v₁,o₀,o₁,n₀,n₁] using num

theorem covered_transfer {k s x : Nat} (prior : EarlierColumns 3 (by decide) k)
    (pk : 0<k/3) (next : k/3+1<k) (gap : s+2≤x) (mid : List Nat) (len : mid.length+2=3)
    (range : ∀u∈mid,s≤u ∧ u≤x) (cell : good (evenCount 3 (by decide)) (k/3) s x) :
    partitionScore 3 (by decide) k (s::x::mid) ≤
      partitionScore 3 (by decide) k ((s+1)::(x-1)::mid) := by
  rcases cell with ⟨a,z,pa,as',xz,cap,check⟩ | direct
  · exact transfer_mass prior pk next pa as' xz gap cap mid len range check
  · exact transfer_patch mid len (fun u hu=>(range u hu).1) (direct (k%3) (by omega) (by omega))

end Dary.Root.TernaryEndpoint
