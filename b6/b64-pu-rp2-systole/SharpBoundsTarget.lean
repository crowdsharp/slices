import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Pu's systolic constant on ℝP² (round metric `sys = π, Area = 2π`): `π^2 / (2 * π) ≤ C` (`C = π/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → (Real.pi * r) ^ 2 / (2 * Real.pi * r ^ 2) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1570796326794897/1000000000000000) := by
  intro r hr
  rw [show (Real.pi*r)^2/(2*Real.pi*r^2)=Real.pi/2 by field_simp [Real.pi_ne_zero,hr.ne']]
  linarith only [Real.pi_lt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
