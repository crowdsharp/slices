import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Sharp lower bound `C` (`C = 0` exact) on the de la Vallée Poussin polynomial `3 + 4 cos θ + cos(2θ)` for all `θ : ℝ`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ : ℝ, C ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0 : ℝ) := by
  intro θ
  rw [Real.cos_two_mul]
  nlinarith only [sq_nonneg (Real.cos θ + 1)]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
