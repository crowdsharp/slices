import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Markoff Number m vs. Squared Lagrange Spectrum Value 9 − 4 / m² (`pareto-w7-markoff-m-vs-lagrange-sq`):
    2D Markoff number m ≥ 1 vs. squared Lagrange number 9 − 4/m². -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 5 ≤ y ∧ y * x ^ 2 ≤ 9 * x ^ 2 - 4

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (13) (1517/169) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
