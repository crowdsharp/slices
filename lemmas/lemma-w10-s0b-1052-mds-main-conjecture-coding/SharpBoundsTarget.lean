/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1052_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1052_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1052-mds-main-conjecture-coding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1052-mds-main-conjecture-coding/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1052-mds-main-conjecture-coding`) feeding `summit-mds-main-conjecture-coding` (Segre's MDS Main Conjecture for Maximum Distance Separable Linear Codes over Odd 𝔽_q):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (28, 4)) -/
def w10_s0b_1052_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((28 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((28 : ℝ) * u i + (4 : ℝ) * v i) * |(28 : ℝ) * u i - (4 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1052_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hu, hv⟩ := h i
  have habs : |28 * u i - 4 * v i| ≤ 28 * u i + 4 * v i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [← pow_two |28 * u i - 4 * v i|, sq_abs] using
    mul_le_mul_of_nonneg_right habs (abs_nonneg (28 * u i - 4 * v i))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
