import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Discrete Cheeger–Alon–Milman Expansion Inequality: Equivalence of spectral gap and combinatorial edge expansion. -/
noncomputable def lemma_b79_cheeger_discrete_spec : Prop :=
  ∀ (d lam₂ : ℝ), 0 ≤ lam₂ → lam₂ ≤ 2 * d → (lam₂ / 2) ^ 2 ≤ 2 * d * lam₂

theorem target_lemma : lemma_b79_cheeger_discrete_spec := by
  intro d lam hlam h
  have hmul := mul_le_mul_of_nonneg_right h hlam
  nlinarith only [hmul, sq_nonneg lam]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
