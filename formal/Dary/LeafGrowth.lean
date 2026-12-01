import Dary.LeafClone
import Dary.LeafDelete

namespace Dary
noncomputable section
open Classical

/-- Counts at an even host, including the empty-host padding convention. -/
def sourceColumn (d : Nat) (hd : 2 ≤ d) (p : Tree) (n : Nat) : Nat :=
  if hn : 0 < n then copies p (evenTree d n hd hn) else 0

@[simp] theorem sourceColumn_zero (d : Nat) (hd : 2 ≤ d) (p : Tree) :
    sourceColumn d hd p 0 = 0 := by simp [sourceColumn]

theorem sourceColumn_positive (d : Nat) (hd : 2 ≤ d) (p : Tree) (n : Nat) (hn : 0 < n) :
    sourceColumn d hd p n = copies p (evenTree d n hd hn) := by simp [sourceColumn, hn]

/-- The smaller-width extremality hypothesis at just this one pattern. -/
def ColumnExtremality (d : Nat) (hd : 2 ≤ d) (p : Tree) : Prop :=
  ∀ t : Tree, Arity d t → copies p t ≤ sourceColumn d hd p (leaves t)

theorem source_cloning_growth {d : Nat} (hd : 2 ≤ d) (p : Tree)
    (he : ColumnExtremality d hd p) (n : Nat) :
    (n + leaves p) * sourceColumn d hd p n ≤ n * sourceColumn d hd p (n+1) := by
  cases n with
  | zero => simp
  | succ n =>
    let t := evenTree d (n+1) hd (by omega)
    have ht : Arity d t := arity_evenTree _ _ _ _
    have hs : leaves t = n+1 := leaves_evenTree _ _ _ _
    have h := cloning_growth hd p t ht (sourceColumn d hd p (n+1+1)) (by
      intro u hu hsize
      simpa only [hsize, hs] using he u hu)
    simpa only [hs, sourceColumn_positive d hd p (n+1) (by omega), t] using h

theorem source_deletion_growth {d : Nat} (hd : 2 ≤ d) (p : Tree) (hp : 0 < leaves p)
    (he : ColumnExtremality d hd p) (n : Nat) :
    (n+1-leaves p) * sourceColumn d hd p (n+1) ≤ (n+1) * sourceColumn d hd p n := by
  cases n with
  | zero => simp [show 1 - leaves p = 0 by omega]
  | succ n =>
    let t := evenTree d (n+1+1) hd (by omega)
    have ht : Arity d t := arity_evenTree _ _ _ _
    have hs : leaves t = n+1+1 := leaves_evenTree _ _ _ _
    have h := deletion_growth p t ht (by omega) (sourceColumn d hd p (n+1)) (by
      intro u hu hsize
      simpa only [hsize,hs,Nat.add_sub_cancel] using he u hu)
    simpa only [hs, sourceColumn_positive d hd p (n+1+1) (by omega), t] using h

end
end Dary
