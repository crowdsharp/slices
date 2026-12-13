import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_128_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_128_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-128-3-sum-of-squares-lasserre-degree-h`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-128-3-sum-of-squares-lasserre-degree-h/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-128-3-sum-of-squares-lasserre-degree-h`) feeding `summit-w10-sum-of-squares-lasserre-degree-hierarchy-frontier` (Sum-of-Squares (SOS) Lasserre Degree-d Integrality Gap for Random CSPs Frontier):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (40, 24)) -/
def w10_new_128_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((40 : ℝ) * u i - (24 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((40 : ℝ) * u i + (24 : ℝ) * v i) * |(40 : ℝ) * u i - (24 : ℝ) * v i|)

theorem target_lemma : w10_new_128_3_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (40:ℝ) * u i := mul_nonneg (by positivity) (h i).1
  have hv : 0 ≤ (24:ℝ) * v i := mul_nonneg (by positivity) (h i).2
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [hu], by linarith only [hv]⟩) (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
