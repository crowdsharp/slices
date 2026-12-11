import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Farey Sequence Growth Frontier: Order N vs. |F_N| / N² -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (N : ℕ), 2 ≤ N ∧ x ≤ (N : ℝ) ∧ y * (N : ℝ) ^ 2 ≤ ((1 + ∑ q ∈ Finset.Icc 1 N, Nat.totient q : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (2 : ℝ) (3/4 : ℝ) := by
  refine ⟨by norm_num,by norm_num,2,by decide,le_rfl,?_⟩
  have h : (1+∑ q ∈ Finset.Icc 1 2, Nat.totient q) = 3 := by decide +kernel
  rw [h]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
