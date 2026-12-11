import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Smooth Plane Curve Degree d vs. Arithmetic Genus (d − 1)(d − 2) / 2 (`pareto-w6-plane-curve-degree-vs-genus`):
    2D degree d ∈ {3, 4, 5, 6} vs. smooth plane curve genus (d − 1)(d − 2)/2. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ d : ℕ, 3 ≤ d ∧ d ≤ 6 ∧ (d : ℝ) ≤ x ∧ y ≤ (((d - 1) * (d - 2) / 2 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (10) := by
  refine ⟨by norm_num, by norm_num, 6, by decide, by decide, ?_, ?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
