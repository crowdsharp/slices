import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Majority Quorum Pigeonhole Intersection Lemma (|Q₁| + |Q₂| > n on Fin n ⟹ (Q₁ ∩ Q₂).Nonempty) (`lemma-majority-quorum-pigeonhole-intersection`): Proves by inclusion–exclusion |Q₁ ∪ Q₂| + |Q₁ ∩ Q₂| = |Q₁| + |Q₂| and |Q₁ ∪ Q₂| ≤ n that any two subsets of Fin n whose cardinalities sum to more than n share at least one common acceptor node. -/
def lemma_majority_quorum_pigeonhole_intersection_spec : Prop :=
  ∀ (n : ℕ) (Q1 Q2 : Finset (Fin n)),
    n < Q1.card + Q2.card → (Q1 ∩ Q2).Nonempty

theorem target_lemma : lemma_majority_quorum_pigeonhole_intersection_spec := by
  classical
  intro n a b large
  apply Finset.card_pos.mp
  have u : (a∪b).card ≤ n := by simpa using Finset.card_le_univ (a∪b)
  have both := Finset.card_union_add_card_inter a b
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
