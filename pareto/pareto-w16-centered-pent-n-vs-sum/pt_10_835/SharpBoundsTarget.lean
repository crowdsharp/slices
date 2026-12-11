import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Cumulative Centered Pentagonal Numbers C₅(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (7 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (5 * (k : ℝ) * ((k : ℝ) - 1) / 2 + 1)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem total (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (5*(k:ℝ)*((k:ℝ)-1)/2+1)) = (n:ℝ)+5*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),ih]
    push_cast
    ring

theorem target_point : pareto_pred (10) (835) := by
  exact ⟨by norm_num,by norm_num,10,by simp,by norm_num,by rw [total]; norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
