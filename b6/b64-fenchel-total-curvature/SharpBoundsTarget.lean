import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Fenchel's total curvature threshold `2π ≥ C` (`C ≈ 6.283185`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := 2 * Real.pi
  (∑ j ∈ Finset.range 5, (1 : ℕ)) = 5 ∧
  (C ≤ k)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3141592653589793/500000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
