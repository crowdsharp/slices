import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(1) Partial Sums (n = 35) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 35, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 1))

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

private theorem beta25 : partialBeta 25 = (77030060483083029083/96845140757687397075 : ℝ) := by
  rw [betaStep 24, betaStep 23, betaStep 22, betaStep 21, betaStep 20, beta20]
  norm_num

private theorem beta30 : partialBeta 30 = (235322937583626308226386/302834755149288490653525 : ℝ) := by
  rw [betaStep 29, betaStep 28, betaStep 27, betaStep 26, betaStep 25, beta25]
  norm_num

private theorem beta35 : partialBeta 35 = (75454987789826394512538029/95206588022703235484688975 : ℝ) := by
  rw [betaStep 34, betaStep 33, betaStep 32, betaStep 31, betaStep 30, beta30]
  norm_num

theorem target_bound : target_pred (75454987789826394512538029/95206588022703235484688975 : ℝ) := by
  change (75454987789826394512538029/95206588022703235484688975 : ℝ) ≤ partialBeta 35
  rw [beta35]

end SharpBounds

#print axioms SharpBounds.target_bound
