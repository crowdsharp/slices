import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Unit 3-ball volume `4π/3 ≥ C` (`C ≈ 4.18879`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (C ≤ (4 / 3 : ℝ) * Real.pi * r ^ 3)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (418879020478639/100000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
