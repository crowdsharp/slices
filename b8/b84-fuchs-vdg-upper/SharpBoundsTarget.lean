import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Fuchs–van de Graaf pure-state identity `∀ F ∈ [0, 1], (Real.sqrt (1 - F^2))^2 + F^2 ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ F : ℝ, 0 ≤ F → F ≤ 1 → (Real.sqrt (1 - F ^ 2)) ^ 2 + F ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro p h₀ h₁
  rw [Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1+p by linarith)])]
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
