import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(1) Partial Sums (n = 23) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 23, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 1))

end SharpBounds

namespace SharpBounds

private noncomputable def partialBeta (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 1)

private theorem betaStep (n : ℕ) :
    partialBeta (n + 1) = partialBeta n + (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
  unfold partialBeta
  rw [Finset.sum_range_succ, pow_one]

private theorem beta0 : partialBeta 0 = 0 := rfl

private theorem beta5 : partialBeta 5 = (263/315 : ℝ) := by
  rw [betaStep 4, betaStep 3, betaStep 2, betaStep 1, betaStep 0, beta0]
  norm_num

private theorem beta10 : partialBeta 10 = (11064338/14549535 : ℝ) := by
  rw [betaStep 9, betaStep 8, betaStep 7, betaStep 6, betaStep 5, beta5]
  norm_num

private theorem beta15 : partialBeta 15 = (116752370597/145568097675 : ℝ) := by
  rw [betaStep 14, betaStep 13, betaStep 12, betaStep 11, betaStep 10, beta10]
  norm_num

private theorem beta20 : partialBeta 20 = (129049485078524/166966608033225 : ℝ) := by
  rw [betaStep 19, betaStep 18, betaStep 17, betaStep 16, betaStep 15, beta15]
  norm_num

private theorem beta23 : partialBeta 23 = (234389556075339277/294362129962575675 : ℝ) := by
  rw [betaStep 22, betaStep 21, betaStep 20, beta20]
  norm_num

theorem target_bound : target_pred (234389556075339277/294362129962575675 : ℝ) := by
  change (234389556075339277/294362129962575675 : ℝ) ≤ partialBeta 23
  rw [beta23]

end SharpBounds

#print axioms SharpBounds.target_bound
