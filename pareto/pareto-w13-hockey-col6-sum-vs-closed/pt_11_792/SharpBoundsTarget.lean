/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_hockey_col6_sum_vs_closed/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Partial Sum Col 6 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (6 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({6, 8, 11} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)) ≤ y

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)) = ((Nat.choose (n + 1) 7) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 6
theorem target_point : pareto_pred 11 792 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 11, by simp, by norm_num, ?_⟩
  rw [column_sum]
  have h : Nat.choose (11 + 1) (6 + 1) = 792 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
