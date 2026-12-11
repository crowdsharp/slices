import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimum purity `Tr(ρ²) = p^2 + (1 - p)^2` of any qubit state: `C ≤ p^2 + (1 - p)^2` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → C ≤ p ^ 2 + (1 - p) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/2) := by
  intro p _ _
  nlinarith only [sq_nonneg (2*p-1)]
end SharpBounds

#print axioms SharpBounds.target_bound
