/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_stirling2_k7_ceil/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. 7^n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (7 : ℝ) ≤ x ∧ (823543 : ℝ) ≤ y ∧ ∃ n ∈ ({7, 9, 11} : Finset ℕ), x ≤ (n : ℝ) ∧ ((7 : ℝ) ^ n) ≤ y

theorem target_point : pareto_pred 11 1977326743 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 11, by simp, by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_point

end CrowdSharp.Pareto
