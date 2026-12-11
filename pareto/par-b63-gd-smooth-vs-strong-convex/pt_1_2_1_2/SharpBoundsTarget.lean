import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Smooth GD Decrease vs. Strong-Convexity Curvature Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ L : ℝ, 0 < L → c1 / L ≤ (1 / L) - (L / 2) * (1 / L) ^ 2) ∧
  (∀ μ x y : ℝ, 0 < μ → (μ / 2) * x^2 + μ * x * (y - x) + c2 * μ * (y - x)^2 ≤ (μ / 2) * y^2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1/2 : ℝ) (1/2 : ℝ) := by
  constructor
  · intro L hL
    apply le_of_eq
    field_simp [ne_of_gt hL]
    <;> ring
  · intro μ x y hμ
    apply le_of_eq
    ring

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
