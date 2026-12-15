import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Graphic Matroid Spanning Tree Frontier: τ(K₄) c₁ vs. τ(K₅) c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let treesKn (n : ℕ) : ℕ := n ^ (n - 2); c1 ≤ (treesKn 4 : ℝ) ∧ c2 ≤ (treesKn 5 : ℝ) ∧ ∀ n : ℕ, 2 ≤ n → 1 ≤ treesKn n

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (16 : ℝ) (125 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn
  exact Nat.one_le_pow (n - 2) n (by omega)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
