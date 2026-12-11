import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace SharpBounds

/-- Quantum Zeno quadratic short-time decay ceiling: `Real.sin θ ^ 2 ≤ C * θ ^ 2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ : ℝ, Real.sin θ ^ 2 ≤ C * θ ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro θ
  simpa only [one_mul] using Real.sin_sq_le_sq (x := θ)

end SharpBounds

#print axioms SharpBounds.target_bound
