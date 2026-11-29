import CSW

open CSW

-- Bind both theorem names to a separately written, fully quantified conclusion.
private abbrev SourceCount : Prop :=
  ∀ (k n : Nat) (hk : 0 < k) (hn : k ≤ n) (host : Tree), leaves host = n →
    copies (evenTree k hk) host ≤ copies (evenTree k hk) (evenTree n (by omega))

example : SourceCount := finite_even_tree_extremality
example : SourceCount := balanced_extremality

example (k n : Nat) (hk : 0 < k) (hn : k ≤ n) (host : Tree) (size : leaves host = n) :
    (MathlibInterface.successfulLeafSets (evenTree k hk) host).card ≤
      (MathlibInterface.successfulLeafSets (evenTree k hk) (evenTree n (by omega))).card :=
  MathlibInterface.successfulLeafSets_card_le k n hk hn host size

example (k n : Nat) (hk : 0 < k) (hn : k ≤ n) (family : Finset Tree)
    (sizes : ∀ h ∈ family, leaves h = n) (included : evenTree n (by omega) ∈ family) :
    family.sup (copies (evenTree k hk)) = copies (evenTree k hk) (evenTree n (by omega)) :=
  MathlibInterface.finiteHostMaximum k n hk hn family sizes included

-- Observations distinguish induced leaf subsets, child order, and rooted shapes.
private def pair := Tree.fork .leaf .leaf
private def triple := Tree.fork .leaf pair
private def four := Tree.fork pair pair
private def five := Tree.fork pair triple
private def comb4 := Tree.fork .leaf (.fork .leaf (.fork .leaf .leaf))
example : copies pair five = 10 := by decide
example : copies four five = 3 := by decide
example : copies four comb4 = 0 := by decide
example : sameShape comb4 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) = true := by decide
example : copies .leaf .leaf = 1 := by decide
example : copies five five = 1 := by decide
