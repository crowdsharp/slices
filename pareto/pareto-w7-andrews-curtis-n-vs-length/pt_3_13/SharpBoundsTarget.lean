import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Akbulut–Kirby Parameter n vs. Total Relator Length 2n + 7 in AK(n) (`pareto-w7-andrews-curtis-n-vs-length`):
    2D parameter n ≥ 1 vs. exact AK(n) relator length 2n + 7. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 2 * x + 7 ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred 3 13 := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
