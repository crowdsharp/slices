import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: NP-Hard Problem vs. Best Algorithm Ratio vs. Inapproximability Threshold -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ y ≤ 1 ∧ ((x ≤ 1 ∧ (7 : ℝ) / 8 ≤ y) ∨ (x ≤ 2 ∧ ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.arccos (Real.cos θ) / Real.pi ≥ (1 - Real.cos θ) / 2 * (y - (1 : ℝ) / 1000)) ∨ (x ≤ 3 ∧ (16 : ℝ) / 17 ≤ y))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (3) (16/17) := by
  refine ⟨by norm_num,by norm_num,by norm_num,Or.inr (Or.inr ⟨le_rfl,le_rfl⟩)⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
