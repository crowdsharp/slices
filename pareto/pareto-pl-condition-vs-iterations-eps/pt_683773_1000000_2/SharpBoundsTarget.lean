import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Inverse Condition Number μ / L vs. Gradient-Descent Iterations K for 10× Error Contraction (`pareto-pl-condition-vs-iterations-eps`):
    2D inverse condition number μ/L vs. exact integer iterations K guaranteeing (1 − μ/L)^K ≤ 1/10. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ 1 ≤ y ∧
  ∃ (K : ℕ), 1 ≤ K ∧ (K : ℝ) ≤ y ∧
    ((1 - x) ^ K) ≤ (1 / 10 : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (683773/1000000) (2) := by
  refine ⟨by norm_num,by norm_num,by norm_num,2,by norm_num,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
