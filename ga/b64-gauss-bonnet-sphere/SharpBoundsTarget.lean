import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Gauss–Bonnet total curvature on `S^2`: `2 * π * χ(S^2) ≥ C` (`4π ≈ 12.56637`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let chi : ℝ := 2
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (C ≤ 2 * Real.pi * chi)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3141592653589793/250000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
