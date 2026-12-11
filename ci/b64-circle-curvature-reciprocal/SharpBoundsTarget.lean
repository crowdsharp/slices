import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Circle curvature-radius invariant `(1 / R) * R ≥ C` for all `R > 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → C ≤ (1 / R) * R

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro r hr
  simp [hr.ne']
end SharpBounds

#print axioms SharpBounds.target_bound
