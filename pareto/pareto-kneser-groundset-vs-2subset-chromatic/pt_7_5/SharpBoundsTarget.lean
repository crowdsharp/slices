import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Kneser Groundset Size n vs. Lovász 2-Subset Chromatic Number n − 2 (`pareto-kneser-groundset-vs-2subset-chromatic`):
    2D groundset size n vs. exact 2-subset Kneser chromatic number n − 2 across 5 ≤ n ≤ 7. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 3 ≤ y ∧
  ∃ n : ℕ, 5 ≤ n ∧ n ≤ 7 ∧
    (n : ℝ) ≤ x ∧ y ≤ ((n - 2 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (7) (5) := by
  refine ⟨by norm_num,by norm_num,7,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
