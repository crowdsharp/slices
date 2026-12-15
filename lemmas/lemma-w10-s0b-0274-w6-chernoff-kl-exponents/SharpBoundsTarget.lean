import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0274_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0274_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0274-w6-chernoff-kl-exponents`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0274-w6-chernoff-kl-exponents/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0274-w6-chernoff-kl-exponents`) feeding `summit-w6-chernoff-kl-exponents` (Chernoff Large-Deviation Binary KL Divergence D_KL(p ‖ q) Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (29, 8)) -/
def w10_s0b_0274_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((29 : ℝ) * u i - (8 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((29 : ℝ) * u i + (8 : ℝ) * v i) * |(29 : ℝ) * u i - (8 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0274_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (29:ℝ) * u i := mul_nonneg (by positivity) (h i).1
  have hv : 0 ≤ (8:ℝ) * v i := mul_nonneg (by positivity) (h i).2
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [hu], by linarith only [hv]⟩) (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
