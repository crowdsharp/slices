/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_rm_dim_r6_2m/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vars m vs. 2^m -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (7 : ℝ) ≤ x ∧ (128 : ℝ) ≤ y ∧ ∃ n ∈ ({7, 9, 12} : Finset ℕ), x ≤ (n : ℝ) ∧ ((2 : ℝ) ^ n) ≤ y

theorem target_point : pareto_pred 12 4096 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
