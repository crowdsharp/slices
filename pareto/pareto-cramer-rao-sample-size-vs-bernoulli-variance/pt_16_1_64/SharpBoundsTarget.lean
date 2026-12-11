/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-cramer-rao-sample-size-vs-bernoulli-variance/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — i.i.d. Bernoulli Sample Size n vs. Minimax Cramér–Rao Worst-Case Unbiased Variance 1 / (4n) (`pareto-cramer-rao-sample-size-vs-bernoulli-variance`):
    2D sample count n vs. Cramér–Rao minimax variance floor 1 / (4n) across 1 ≤ n ≤ 16. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 16 ∧
    (n : ℝ) ≤ x ∧
    1 / (4 * (n : ℝ)) ≤ y

theorem target_point : pareto_pred 16 (1/64) := by
  exact ⟨by norm_num,by norm_num,16,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
