import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Complete Graph Order n vs. Foster Single-Edge Effective Resistance 2 / n (`pareto-foster-clique-order-vs-single-edge-effective-resistance`):
    2D complete graph order n ∈ {3, 4, 5} vs. exact single-edge effective resistance 2/n. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ (2 : ℝ) / 5 ≤ y ∧
  ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧
    (n : ℝ) ≤ x ∧ (2 : ℝ) / (n : ℝ) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (2/5) := by
  refine ⟨by norm_num,by norm_num,5,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
