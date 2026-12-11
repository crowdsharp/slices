import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. n/12 Ceiling -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (13 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({13, 26, 39} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) / (12 : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (39) (13/4) := by
  refine ⟨by norm_num,by norm_num,39,by simp,by norm_num,?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
