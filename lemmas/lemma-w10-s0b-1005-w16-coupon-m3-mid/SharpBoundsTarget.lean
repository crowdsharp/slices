import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1005_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1005_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1005-w16-coupon-m3-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1005-w16-coupon-m3-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1005-w16-coupon-m3-mid`) feeding `summit-w16-coupon-m3-mid` (Coupon Moment n² H_n^(3) Mid-Scale Envelope Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (22, 3)) -/
def w10_s0b_1005_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((22 : ℝ) * u i - (3 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((22 : ℝ) * u i + (3 : ℝ) * v i) * |(22 : ℝ) * u i - (3 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1005_spec := by
  intro n u v huv
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hu, hv⟩ := huv i
  have h : |22 * u i - 3 * v i| ≤ 22 * u i + 3 * v i := by
    rw [abs_le]
    constructor <;> linarith only [hu, hv]
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
