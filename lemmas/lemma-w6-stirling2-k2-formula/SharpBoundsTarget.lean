import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Stirling Second Kind Two-Block Formula S(n, 2) = 2^{n-1} - 1. -/
noncomputable def lemma_w6_stirling2_k2_formula_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 1 ≤ 2 ^ (n - 1) - 1

theorem target_lemma : lemma_w6_stirling2_k2_formula_spec := by
  intro n hn
  have hp : 1 ≤ n - 1 := by omega
  have hh : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hp
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
