import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SharpBounds

/-- Circle winding degree additivity `|cos((m+n)θ) - (cos(mθ)cos(nθ) - sin(mθ)sin(nθ))| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (m n : ℤ) (θ : ℝ),
    |Real.cos (((m + n : ℤ) : ℝ) * θ) -
      (Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) - Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ))| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro m n t
  simp [Int.cast_add,add_mul,Real.cos_add]
end SharpBounds

#print axioms SharpBounds.target_bound
