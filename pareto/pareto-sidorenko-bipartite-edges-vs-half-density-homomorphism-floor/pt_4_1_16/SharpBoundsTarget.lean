import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Complete Bipartite Edge Count e = ab vs. Sidorenko Density-1/2 Homomorphism Floor 2^{−ab} (`pareto-sidorenko-bipartite-edges-vs-half-density-homomorphism-floor`):
    2D complete bipartite edge count e ∈ {2, 4, 6} vs. exact Sidorenko p = 1/2 homomorphism floor 2^{−e}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ x ≤ 6 ∧ (1 : ℝ) / 64 ≤ y ∧
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧
    x ≤ (2 * m : ℝ) ∧ y ≤ ((1 : ℝ) / 2) ^ (2 * m)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (1/16) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 2, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
