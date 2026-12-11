import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Complete Graph Order n vs. Aldous Uniform Random-Transposition Spectral Gap 2 / (n − 1) (`pareto-aldous-clique-order-vs-uniform-transposition-gap`):
    2D clique order n ∈ {3, 4, 5} vs. exact normalized uniform-edge interchange spectral gap 2 / (n − 1). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ x ≤ 5 ∧ (1 : ℝ) / 2 ≤ y ∧
  ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧
    x ≤ (n : ℝ) ∧ y ≤ (2 : ℝ) / ((n - 1 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (1) := by
  refine ⟨le_rfl, by norm_num, by norm_num, 3, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
