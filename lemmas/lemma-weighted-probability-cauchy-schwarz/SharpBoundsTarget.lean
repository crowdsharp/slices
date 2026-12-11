/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_weighted_probability_cauchy_schwarz/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Probability-Weighted L²(p) Cauchy–Schwarz Inequality ((∑ a_x b_x p_x)² ≤ (∑ a_x² p_x)(∑ b_x² p_x)) (`lemma-weighted-probability-cauchy-schwarz`): Proves weighted L²(p) Cauchy–Schwarz for any nonnegative weight function p : Ω → ℝ≥0. -/
def lemma_weighted_probability_cauchy_schwarz_spec : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p a b : Ω → ℝ),
    (∀ x : Ω, 0 ≤ p x) →
    (∑ x : Ω, a x * b x * p x) ^ 2 ≤
      (∑ x : Ω, (a x) ^ 2 * p x) * (∑ x : Ω, (b x) ^ 2 * p x)

private theorem wcauchy {Ω : Type} [Fintype Ω] (p a b : Ω → ℝ) (hp : ∀ x, 0≤p x) :
    (∑ x : Ω, a x*b x*p x)^2 ≤
      (∑ x : Ω, (a x)^2*p x)*(∑ x : Ω, (b x)^2*p x) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (sq_nonneg _) (hp i)
  · intro i _
    exact mul_nonneg (sq_nonneg _) (hp i)
  · intro i _
    exact le_of_eq (by ring)

theorem target_lemma : lemma_weighted_probability_cauchy_schwarz_spec := wcauchy

#print axioms target_lemma

end CrowdSharp.Lemmas
