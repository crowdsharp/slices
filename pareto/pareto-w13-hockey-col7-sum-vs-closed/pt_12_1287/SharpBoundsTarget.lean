/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_hockey_col7_sum_vs_closed/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Partial Sum Col 7 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (7 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({7, 9, 12} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)) ≤ y

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)) = ((Nat.choose (n + 1) 8) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 7

theorem target_point : pareto_pred 12 1287 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  rw [column_sum]
  have h : Nat.choose (12 + 1) (7 + 1) = 1287 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
