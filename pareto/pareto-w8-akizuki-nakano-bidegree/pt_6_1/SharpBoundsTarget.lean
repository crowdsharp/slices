import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Form Degree p vs. Akizuki–Nakano Minimum Vanishing Degree q = n + 1 − p (n = 6) (`pareto-w8-akizuki-nakano-bidegree`):
    2D Akizuki–Nakano vanishing trade-off p + q ≥ n + 1 on a 6-fold. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ x ≤ 6 ∧ 7 - x ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (1) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
