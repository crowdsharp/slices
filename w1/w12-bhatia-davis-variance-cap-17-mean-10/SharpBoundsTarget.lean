/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-bhatia-davis-variance-cap-17-mean-10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-bhatia-davis-variance-cap-17-mean-10` — Probability · Moment & Concentration Inequalities):
    Bhatia–Davis Mean-Constrained Variance Upper Bound on [0, 17] at Expectation μ = 10.
    R. Bhatia and C. Davis's (2000) exact mean-pinned variance ceiling (M − μ)(μ − 0) = 70 on [0, 17] at mean μ = 10, strictly improving Popoviciu's (1935) bound M²/4 = 289/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (17 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (10 : ℝ) →
    (∑ i : Fin n, w i * (x i - (10 : ℝ)) ^ 2) ≤ C

private theorem variance_cap {n : ℕ} (w x : Fin n → ℝ) (M μ : ℝ)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ M)
    (hw : (∑ i, w i) = 1) (hμ : (∑ i, w i * x i) = μ) :
    (∑ i, w i * (x i - μ) ^ 2) ≤ (M - μ) * μ := by
  calc
    _ ≤ ∑ i, w i * ((M - 2 * μ) * x i + μ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (h i).1
      nlinarith only [mul_nonneg (h i).2.1 (sub_nonneg.mpr (h i).2.2)]
    _ = ∑ i, ((M - 2 * μ) * (w i * x i) + μ ^ 2 * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hμ]
      ring

theorem target_bound : target_pred 70 := by
  refine ⟨by norm_num, ?_⟩
  intro n w x h hw hm
  have hb := variance_cap w x 17 10 h hw hm
  norm_num at hb
  exact hb

#print axioms target_bound

end SharpBounds
