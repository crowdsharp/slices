import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-lqr-effort-vs-value-p8-a3`): Control-effort penalty `r_pen` (lower is cheaper actuator weight)
    vs. guaranteed quadratic Bellman value floor `val_c` (higher is tighter cost certificate). -/
def pareto_pred (r_pen val_c : ℝ) : Prop :=
  0 < r_pen ∧ 0 < val_c ∧ ∀ x u : ℝ,
    val_c * (x ^ 2) ≤ r_pen * (u ^ 2) + (8 : ℝ) * ((3 : ℝ) * x + u) ^ 2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (216/35) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x u
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 35/4) (sq_nonneg (u - (-96/35 : ℝ)*x))
  nlinarith only [h]

theorem upper_bound_for_any_valid_value (C : ℝ) (h : pareto_pred (3/4) C) : C ≤ (216/35 : ℝ) := by
  have hx := h.2.2 1 (-96/35)
  norm_num at hx
  exact hx

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.upper_bound_for_any_valid_value
