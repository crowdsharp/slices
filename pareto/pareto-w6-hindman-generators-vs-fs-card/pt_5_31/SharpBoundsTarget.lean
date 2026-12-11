import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Generator Count k vs. Maximum Finite-Sums Cardinality |FS(x₁,…,x_k)| = 2^k − 1 (`pareto-w6-hindman-generators-vs-fs-card`):
    2D generator count k ∈ {2, 3, 4, 5} vs. finite-sums cardinality 2^k − 1. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 3 ≤ y ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ 5 ∧ (k : ℝ) ≤ x ∧ y ≤ ((2 ^ k - 1 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (31) := by
  refine ⟨by norm_num,by norm_num,5,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
