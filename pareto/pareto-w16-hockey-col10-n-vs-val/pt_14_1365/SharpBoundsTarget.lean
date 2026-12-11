/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_hockey_col10_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Col 10 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (10 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({10, 12, 14} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose (n + 1) (10 + 1)) : ℝ)) ≤ y

theorem target_point : pareto_pred 14 1365 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 14, by simp, by norm_num, ?_⟩
  have h : Nat.choose (14 + 1) (10 + 1) = 1365 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
