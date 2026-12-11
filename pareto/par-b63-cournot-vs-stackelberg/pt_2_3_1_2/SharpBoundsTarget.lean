import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Oligopoly Frontier: Cournot Output c₁ vs. Stackelberg Leader Share c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ a q1 q2 : ℝ, 0 < a → q1 = (a - q2) / 2 → q2 = (a - q1) / 2 → c1 * a ≤ q1 + q2) ∧
  (∀ a : ℝ, 0 < a → c2 * a ≤ a / 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (2/3:ℝ) (1/2:ℝ) := by
  constructor
  · intro a q₁ q₂ h₀ h₁ h₂
    linarith
  · intro a ha
    linarith

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
