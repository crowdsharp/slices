import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Isotropic Vector Leverage Sparsity 1 / α vs. Kadison–Singer 2-Partition Spectral Norm (1 + √(2α))² (`pareto-mss-sparsity-vs-kadison-singer-discrepancy`):
    2D inverse leverage 1/α vs. 2-partition spectral ceiling y Pareto frontier in Weaver's KS₂ formulation. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
    1 / α ≤ x ∧
    ((1 + Real.sqrt (2 * α)) ^ 2) / 2 ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (9/8) := by
  refine ⟨by norm_num,by norm_num,1/8,by norm_num,by norm_num,by norm_num,?_⟩
  rw [show (2:ℝ)*(1/8)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
