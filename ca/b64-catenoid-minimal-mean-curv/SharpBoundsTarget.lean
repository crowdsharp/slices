import Mathlib.Analysis.Complex.Trigonometric

namespace SharpBounds

/-- Catenoid minimal surface mean curvature `|1/cosh(z)^2 - 1/cosh(z)^2| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℝ, |(1 / (Real.cosh z) ^ 2) + (-(1 / (Real.cosh z) ^ 2))| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro z
  simp
end SharpBounds

#print axioms SharpBounds.target_bound
