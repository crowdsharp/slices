import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Nodes n vs. Quaternary Fuss–Catalan C_n^(4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 5, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((Nat.choose (4 * n) n) / (3 * n + 1) : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (420732) := by
  exact ⟨by norm_num,by norm_num,8,by simp,by norm_num,by norm_num [Nat.choose_eq_descFactorial_div_factorial]⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
