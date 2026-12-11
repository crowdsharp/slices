/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0199_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0199_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0199-w3-shannon-binary-entropy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0199-w3-shannon-binary-entropy/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0199-w3-shannon-binary-entropy`) feeding `summit-w3-shannon-binary-entropy` (Shannon Binary Entropy H₂(p) Exact Rational Checkpoints Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (36, 6)) -/
def w10_s0b_0199_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((36 : ℝ) * u i - (6 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((36 : ℝ) * u i + (6 : ℝ) * v i) * |(36 : ℝ) * u i - (6 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0199_spec := by
  intro n u v h
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hu : 0 ≤ (36 : ℝ) * u i := mul_nonneg (by norm_num) (h i).1
  have hv : 0 ≤ (6 : ℝ) * v i := mul_nonneg (by norm_num) (h i).2
  have habs : |(36 : ℝ) * u i - (6 : ℝ) * v i| ≤ 36 * u i + 6 * v i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
