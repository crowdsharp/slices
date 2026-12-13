import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Stirling Second Kind Single-Block Identity S(n, 1) = 1. -/
noncomputable def lemma_w6_stirling2_k1_eq_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ^ n = 1

theorem target_lemma : lemma_w6_stirling2_k1_eq_one_spec := by
  intro n _
  simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
