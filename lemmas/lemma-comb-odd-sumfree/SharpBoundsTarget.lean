import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Odd Integers Form a Sum-Free Subset of ℕ. -/
noncomputable def lemma_comb_odd_sumfree_spec : Prop :=
  ∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → (a + b) % 2 ≠ 1

theorem target_lemma : lemma_comb_odd_sumfree_spec := by
  intro a b ha hb
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
