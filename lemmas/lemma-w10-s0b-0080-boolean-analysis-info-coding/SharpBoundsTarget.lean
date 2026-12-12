import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0080_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0080_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0080-boolean-analysis-info-coding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0080-boolean-analysis-info-coding/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0080-boolean-analysis-info-coding`) feeding `summit-boolean-analysis-info-coding` (Boolean Function Analysis, Incompressibility & Coding Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (40, 3)) -/
def w10_s0b_0080_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((40 : ℝ) * u i - (3 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((40 : ℝ) * u i + (3 : ℝ) * v i) * |(40 : ℝ) * u i - (3 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0080_spec := by
  intro n u v huv
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hu, hv⟩ := huv i
  have h : |40 * u i - 3 * v i| ≤ 40 * u i + 3 * v i := by
    rw [abs_le]
    constructor <;> linarith only [hu, hv]
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
