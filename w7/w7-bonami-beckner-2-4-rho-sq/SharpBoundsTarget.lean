import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Critical Squared Noise Parameter ρ² for (2, 4) Hypercontractivity (Exact C = 1/3) (`w7-bonami-beckner-2-4-rho-sq`):
    Exact Bonami–Beckner (2, 4) threshold ρ² = (2-1)/(4-1) = 1/3. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / 3 ∧ ∀ (a b : ℝ), 0 ≤ C → a ^ 4 + 6 * C * a ^ 2 * b ^ 2 + C ^ 2 * b ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 3) := by
  refine ⟨le_rfl, ?_⟩
  intro a b _
  nlinarith only [sq_nonneg (b ^ 2)]
end SharpBounds

#print axioms SharpBounds.target_bound
