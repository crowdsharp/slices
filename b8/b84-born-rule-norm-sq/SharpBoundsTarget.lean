import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SharpBounds

/-- Born rule probability conservation on the Bloch sphere: `cos (θ/2)^2 + sin (θ/2)^2 ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ : ℝ, Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro t
  simpa only [add_comm] using (Real.sin_sq_add_cos_sq (t/2)).le
end SharpBounds

#print axioms SharpBounds.target_bound
