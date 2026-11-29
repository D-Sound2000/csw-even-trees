import CSW.Tree

namespace CSW

/-- Zero-extended number of copies of the recursively even pattern of size s. -/
def count (s : Nat) (T : Tree) : Nat :=
  if hs : 0 < s then copies (evenTree s hs) T else 0

/-- Balanced-host table, with the pattern index first. -/
def F (s n : Nat) : Nat :=
  if hn : 0 < n then count s (evenTree n hn) else 0

theorem count_pos {s : Nat} (hs : 0 < s) (T : Tree) :
    count s T = copies (evenTree s hs) T := by
  simp [count, hs]

theorem balanced_count_pos {n : Nat} (hn : 0 < n) (s : Nat) :
    F s n = count s (evenTree n hn) := by
  simp [F, hn]

theorem count_zero (T : Tree) : count 0 T = 0 := by simp [count]
theorem zero_host (s : Nat) : F s 0 = 0 := by simp [F]

/-- Quantifying over the host directly is equivalent to the original two-size statement. -/
theorem source_iff_count :
    CSWConjecture1 ↔
      ∀ (k : Nat) (T : Tree), 0 < k → k ≤ leaves T → count k T ≤ F k (leaves T) := by
  constructor
  · intro h k T hk hkn
    have hn : 0 < leaves T := Nat.lt_of_lt_of_le hk hkn
    simpa [count, F, hk, hn] using h k (leaves T) hk hkn T rfl
  · intro h k n hk hkn T hn
    subst n
    have hpos : 0 < leaves T := Nat.lt_of_lt_of_le hk hkn
    simpa [count, F, hk, hpos] using h k T hk hkn

end CSW
