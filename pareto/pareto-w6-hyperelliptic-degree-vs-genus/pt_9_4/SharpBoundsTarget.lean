import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Hyperelliptic Polynomial Degree d vs. Curve Genus g = ⌊(d − 1)/2⌋ (`pareto-w6-hyperelliptic-degree-vs-genus`):
    2D hyperelliptic degree d ∈ {3, 5, 7, 9} vs. exact curve genus g ∈ {1, 2, 3, 4}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ d : ℕ, 3 ≤ d ∧ d ≤ 9 ∧ (d : ℝ) ≤ x ∧ y ≤ (((d - 1) / 2 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (9) (4) := by
  refine ⟨by norm_num, by norm_num, 9, by decide, by decide, ?_, ?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
