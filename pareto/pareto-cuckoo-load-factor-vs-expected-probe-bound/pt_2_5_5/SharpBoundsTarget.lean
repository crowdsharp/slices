import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Cuckoo Hashing Load Factor α = m / n vs. Geometric Relocation Chain Sum 1 / (1 − 2α) (`pareto-cuckoo-load-factor-vs-expected-probe-bound`):
    2D load factor α < 1/2 vs. geometric Cuckoo probe-series factor 1 / (1 − 2α) Pareto trade-off. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 / 2 ∧ 1 < y ∧
  ∃ α : ℝ, 1 / 8 ≤ α ∧ α ≤ 9 / 20 ∧
    x ≤ α ∧
    1 / (1 - 2 * α) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (2/5) (5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 2/5, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
