import CSW.Theorem
import CSW.Conformance

namespace SourceFirstAudit
open CSW CSW.Subsets

-- Independent reconstruction of the page-8 quantifiers. All binders are consumed.
example : ∀ (k n : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) (T : Tree), leaves T = n →
    copies (evenTree k hk) T ≤ copies (evenTree k hk) (evenTree n (Nat.le_trans hk hkn)) :=
  CSW.balanced_extremality

-- Replace both canonical representatives by arbitrary recursively even trees,
-- and count the lengths of the duplicate-free lists of genuinely inducing subsets.
theorem extremal_distinct_subsets (P E T : Tree) (hp : IsEven P) (he : IsEven E)
    (sameSize : leaves E = leaves T) (fits : leaves P ≤ leaves T) :
    (copySubsets P T).length ≤ (copySubsets P E).length := by
  rw [← copies_eq_subset_cardinality, ← copies_eq_subset_cardinality]
  let k := leaves P
  let n := leaves T
  have hp' : sameShape P (evenTree k (leaves_pos P)) = true := sameShape_evenTree_of_isEven P hp
  have he' : sameShape E (evenTree n (leaves_pos T)) = true := by
    simpa only [sameSize] using sameShape_evenTree_of_isEven E he
  calc
    copies P T = copies (evenTree k (leaves_pos P)) T := copies_congr_pattern hp' T
    _ ≤ copies (evenTree k (leaves_pos P)) (evenTree n (leaves_pos T)) :=
      CSW.balanced_extremality k n (leaves_pos P) fits T rfl
    _ = copies (evenTree k (leaves_pos P)) E := (copies_congr_host _ he').symm
    _ = copies P E := (copies_congr_pattern hp' E).symm

-- A strict universal bound would fail on the whole selected even tree.
example : ¬ (copies (.fork .leaf .leaf) (.fork .leaf .leaf) <
             copies (.fork .leaf .leaf) (.fork .leaf .leaf)) := by decide

#print CSW.CSWConjecture1
#print CSW.finite_even_tree_extremality
set_option pp.proofs true in
#print CSW.balanced_extremality
#check CSW.Subsets.mem_copySubsets_iff
#check CSW.Subsets.nodup_copySubsets
#check SourceFirstAudit.extremal_distinct_subsets
#print axioms CSW.finite_even_tree_extremality
#print axioms CSW.balanced_extremality
#print axioms CSW.Certificate.witness_step
#print axioms CSW.Certificate.witness_gap
#print axioms CSW.clone_lower_growth
#print axioms CSW.Exchange.conjecture_of_minor_step
#print axioms CSW.Growth.crossing_gap_error
#print axioms CSW.Subsets.copies_eq_subset_cardinality
#print axioms SourceFirstAudit.extremal_distinct_subsets

end SourceFirstAudit
