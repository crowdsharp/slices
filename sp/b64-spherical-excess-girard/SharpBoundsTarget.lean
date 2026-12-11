import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Girard's spherical excess for the tri-rectangular octant triangle: `A + B + C - π ≥ C_val` (`π/2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let α : ℝ := Real.pi / 2
  let β : ℝ := Real.pi / 2
  let γ : ℝ := Real.pi / 2
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ α + β + γ - Real.pi)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (98174770424681/62500000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
