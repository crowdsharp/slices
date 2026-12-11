/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_stirling2_k6_ceil/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. 6^n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (6 : ℝ) ≤ x ∧ (46656 : ℝ) ≤ y ∧ ∃ n ∈ ({6, 8, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ ((6 : ℝ) ^ n) ≤ y

theorem target_point : pareto_pred 10 60466176 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_point

end CrowdSharp.Pareto
