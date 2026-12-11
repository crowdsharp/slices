/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_hockey_col9_sum/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Sum Col 9 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (9 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({9, 11, 13} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 9 n, ((Nat.choose k 9) : ℝ)) ≤ y

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 9 n, ((Nat.choose k 9) : ℝ)) = ((Nat.choose (n + 1) 10) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 9

theorem target_point : pareto_pred 13 1001 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 13, by simp, by norm_num, ?_⟩
  rw [column_sum]
  have h : Nat.choose (13 + 1) (9 + 1) = 1001 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
