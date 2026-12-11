import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Sufficient-Statistic Sample Size n vs. Rao–Blackwell Variance Reduction Ratio Var(X̄_n) / Var(X₁) = 1 / n (`pareto-rao-blackwell-sample-size-vs-single-coin-ratio`):
    2D sample size n vs. Rao–Blackwell variance contraction ratio 1 / n across 1 ≤ n ≤ 10. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 10 ∧
    (n : ℝ) ≤ x ∧
    1 / (n : ℝ) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (1/10) := by
  refine ⟨by norm_num,by norm_num,10,?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
