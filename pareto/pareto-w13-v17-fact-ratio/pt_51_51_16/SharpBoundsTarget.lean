import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. n/16 Ceiling -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (17 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({17, 34, 51} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) / (16 : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (51) (51/16) := by
  refine ⟨by norm_num,by norm_num,51,by simp,by norm_num,?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
