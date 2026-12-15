import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- Griesmer Bound Dimension Monotonicity g(k, d) ≤ g(k+1, d). -/
noncomputable def lemma_w8_griesmer_monotone_k_spec : Prop :=
  ∀ k d : ℕ, ∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i ≤ ∑ i ∈ Finset.range (k + 1), (d + 2 ^ i - 1) / 2 ^ i

theorem target_lemma : lemma_w8_griesmer_monotone_k_spec := by
  intro k d
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
