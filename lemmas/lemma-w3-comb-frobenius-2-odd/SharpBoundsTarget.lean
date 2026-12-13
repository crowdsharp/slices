import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Frobenius Number g(2, 2k+1) = 2k - 1 for k ≥ 1. -/
noncomputable def lemma_w3_comb_frobenius_2_odd_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 * (2 * k + 1) - 2 - (2 * k + 1) = 2 * k - 1

theorem target_lemma : lemma_w3_comb_frobenius_2_odd_spec := by
  intro k hk
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
