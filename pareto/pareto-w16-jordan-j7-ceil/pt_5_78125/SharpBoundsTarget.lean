/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_jordan_j7_ceil/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. n^7 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (128 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 3, 5} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 7) ≤ y

theorem target_point : pareto_pred 5 78125 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 5, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
