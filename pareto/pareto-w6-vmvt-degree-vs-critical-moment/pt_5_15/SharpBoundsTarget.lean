import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Moment-Curve Degree k vs. Critical Vinogradov Mean-Value Exponent s_k = k(k+1)/2 (`pareto-w6-vmvt-degree-vs-critical-moment`):
    2D degree k ∈ {2, 3, 4, 5} vs. exact VMVT critical moment s_k = k(k+1)/2. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 3 ≤ y ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ 5 ∧ (k : ℝ) ≤ x ∧ y ≤ ((k * (k + 1) / 2 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (15) := by
  refine ⟨by norm_num,by norm_num,5,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
