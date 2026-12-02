import Dary.TreeCompact
import Dary.StarHost
import Dary.RootReduction

namespace Dary
noncomputable section
open Classical

theorem list_length_le_sum_of_pos (l : List Nat) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem arity_le_node_leaves {d m : Nat} {ch : Fin m → Tree} (h : Arity d (.node m ch)) :
    m ≤ leaves (.node m ch) := by
  simpa only [List.length_ofFn, leaves] using
    list_length_le_sum_of_pos (List.ofFn fun i => leaves (ch i))
      (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact Root.positive_leaves (h.2.2 i))

theorem eq_leaf_of_size_one {d : Nat} {t : Tree} (h : Arity d t) (hs : leaves t = 1) :
    t = .leaf := by
  cases t with
  | leaf => rfl
  | node m ch =>
    have hm := h.1
    have hc := arity_le_node_leaves h
    omega

theorem eq_star_of_size_two {d : Nat} {t : Tree} (h : Arity d t) (hs : leaves t = 2) :
    t = star 2 := by
  cases t with
  | leaf => contradiction
  | node m ch =>
    have hm := h.1
    have hc := arity_le_node_leaves h
    obtain rfl : m = 2 := by omega
    have hp0 := Root.positive_leaves (h.2.2 (0 : Fin 2))
    have hp1 := Root.positive_leaves (h.2.2 (1 : Fin 2))
    have ha : leaves (ch 0) + leaves (ch 1) = 2 := by simpa [leaves, List.ofFn_succ] using hs
    have h0 := eq_leaf_of_size_one (h.2.2 (0 : Fin 2)) (by omega)
    have h1 := eq_leaf_of_size_one (h.2.2 (1 : Fin 2)) (by omega)
    have equal : ch = (fun _ => .leaf) := by
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> assumption
    rw [equal]
    rfl

theorem matches_pair_iff {d : Nat} (t : Tree) (ht : Arity d t) (s : Selection t) :
    Matches (star 2) (restrict t s) ↔ s.card = 2 := by
  constructor
  · intro h
    simpa using matches_card h
  · intro hs
    cases he : restrict t s with
    | none =>
      have hz := (restrict_none_iff_empty _ _).mp he
      simp [hz] at hs
    | some u =>
      have hu := eq_star_of_size_two (arity_restrict ht he) ((leaves_restrict he).trans hs)
      subst u
      exact ⟨_,rfl,SameShape.refl _⟩

theorem copies_pair {d : Nat} (t : Tree) (ht : Arity d t) :
    copies (star 2) t = (leaves t).choose 2 := by
  have hh : ((selectionSets t).filter fun s => Matches (star 2) (restrict t s)) =
      (selectionSets t).filter fun s => s.card = 2 := by
    ext s
    simp only [Finset.mem_filter, mem_selectionSets, true_and, matches_pair_iff t ht]
  rw [copies, hh, selectionSize_card]

theorem extremality_two {d n : Nat} (hd : 2 ≤ d) (hn : 0 < n) (t : Tree) (ht : Arity d t)
    (he : leaves t = n) :
    copies (evenTree d 2 hd (by decide)) t = copies (evenTree d 2 hd (by decide)) (evenTree d n hd hn) := by
  rw [evenTree_star hd (by decide) hd, copies_pair t ht, copies_pair _ (arity_evenTree _ _ _ _), he, leaves_evenTree]

end
end Dary
