import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Sharp Rademacher sub-Gaussian MGF bound: `cosh t ≤ exp (C * t^2)` for all `t : ℝ` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, Real.cosh t ≤ Real.exp (C * t ^ 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/2 : ℝ) := by
  refine ⟨by norm_num, fun t => ?_⟩
  convert Real.cosh_le_exp_half_sq t using 2 <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
