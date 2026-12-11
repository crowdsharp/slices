import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Maximum purity `Tr(ρ²) = p^2 + (1 - p)^2` of any qubit state: `p^2 + (1 - p)^2 ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ^ 2 + (1 - p) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro p h₀ h₁
  nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
end SharpBounds

#print axioms SharpBounds.target_bound
