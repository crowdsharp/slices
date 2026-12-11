/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_stirling2_k5_kn_ceil/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Set Size n vs. 5^n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (5 : ℝ) ≤ x ∧ (3125 : ℝ) ≤ y ∧ ∃ n ∈ ({5, 7, 9} : Finset ℕ), x ≤ (n : ℝ) ∧ ((5 : ℝ) ^ n) ≤ y

theorem target_point : pareto_pred 9 1953125 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 9, by simp, by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_point

end CrowdSharp.Pareto
