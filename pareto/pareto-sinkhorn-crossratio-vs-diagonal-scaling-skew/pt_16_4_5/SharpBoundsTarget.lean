import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — 2×2 Positive Matrix Cross-Ratio θ = (a₁₁ a₂₂)/(a₁₂ a₂₁) vs. Sinkhorn Doubly-Stochastic Diagonal √θ / (1 + √θ) (`pareto-sinkhorn-crossratio-vs-diagonal-scaling-skew`):
    2D positive cross-ratio θ ≥ 1 vs. Sinkhorn-scaled diagonal weight √θ / (1 + √θ) frontier. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 / 2 ≤ y ∧ y < 1 ∧
  ∃ θ : ℝ, 1 ≤ θ ∧ θ ≤ 16 ∧
    θ ≤ x ∧ y ≤ Real.sqrt θ / (1 + Real.sqrt θ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (16) (4/5) := by
  refine ⟨by norm_num,by norm_num,by norm_num,16,by norm_num,le_rfl,le_rfl,?_⟩
  rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
