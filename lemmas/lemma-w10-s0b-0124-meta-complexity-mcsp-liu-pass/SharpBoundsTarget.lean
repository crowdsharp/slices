/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0124_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0124_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0124-meta-complexity-mcsp-liu-pass`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0124-meta-complexity-mcsp-liu-pass/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0124-meta-complexity-mcsp-liu-pass`) feeding `summit-meta-complexity-mcsp-liu-pass` (Meta-Complexity, MCSP, Liu–Pass (OWF ⇔ K^t) & Hirahara Reductions Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (2, 5)) -/
def w10_s0b_0124_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((2 : ℝ) * u i - (5 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((2 : ℝ) * u i + (5 : ℝ) * v i) * |(2 : ℝ) * u i - (5 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0124_spec := by
  intro n u v h
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hu : 0 ≤ (2 : ℝ) * u i := mul_nonneg (by norm_num) (h i).1
  have hv : 0 ≤ (5 : ℝ) * v i := mul_nonneg (by norm_num) (h i).2
  have habs : |(2 : ℝ) * u i - (5 : ℝ) * v i| ≤ 2 * u i + 5 * v i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
