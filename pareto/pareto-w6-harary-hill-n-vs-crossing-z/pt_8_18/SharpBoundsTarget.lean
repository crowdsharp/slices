import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Complete Graph Order n vs. Harary–Hill Conjectured Crossing Number Z(n) (`pareto-w6-harary-hill-n-vs-crossing-z`):
    2D complete-graph order n ∈ {5, 6, 7, 8} vs. exact Harary–Hill crossing number Z(n). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n : ℕ, 5 ≤ n ∧ n ≤ 8 ∧ (n : ℝ) ≤ x ∧
    y ≤ (((n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (18) := by
  refine ⟨by norm_num, by norm_num, 8, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
