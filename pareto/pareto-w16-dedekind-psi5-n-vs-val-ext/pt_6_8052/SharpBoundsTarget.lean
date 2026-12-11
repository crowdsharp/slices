import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. ψ_5(n) (Extended Window) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (33 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 5 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5))) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (8052) := by
  refine ⟨by norm_num,by norm_num,6,by simp,by norm_num,?_⟩
  have hp : (6:ℕ).primeFactors = {2,3} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
