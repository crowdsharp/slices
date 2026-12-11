import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Ambient Finite-Field Dimension d vs. Dvir Polynomial-Method Kakeya Prefactor 1 / d! (`pareto-dvir-kakeya-dimension-vs-simplex-density`):
    2D dimension d vs. Dvir simplex prefactor 1 / d! Pareto frontier across 2 ≤ d ≤ 5. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧
  ∃ d : ℕ, 2 ≤ d ∧ d ≤ 5 ∧
    x ≤ (d : ℝ) ∧
    y ≤ 1 / (Nat.factorial d : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (1/120) := by
  refine ⟨by norm_num,by norm_num,5,?_⟩
  norm_num [Nat.factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
