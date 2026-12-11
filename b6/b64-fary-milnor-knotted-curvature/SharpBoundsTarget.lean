import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Fáry–Milnor knotted total curvature threshold `4π ≥ C` (`C ≈ 12.56637`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := 4 * Real.pi
  (∑ j ∈ Finset.range 6, (1 : ℕ)) = 6 ∧
  (C ≤ k)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3141592653589793/250000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
