/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-samuelson-sample-size-vs-outlier-zscore-cap/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Finite Sample Size n vs. Samuelson Maximum Studentized Z-Score √(n − 1) (`pareto-samuelson-sample-size-vs-outlier-zscore-cap`):
    2D sample size n vs. sharp Samuelson maximum Z-score √(n − 1) Pareto frontier across 2 ≤ n ≤ 17. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 17 ∧
    x ≤ (n : ℝ) ∧ Real.sqrt ((n : ℝ) - 1) ≤ y

theorem target_point : pareto_pred 17 4 := by
  refine ⟨by norm_num,by norm_num,17,by decide,by decide,by norm_num,?_⟩
  have h : Real.sqrt ((17:ℝ)-1) = 4 := by
    rw [show (17:ℝ)-1=4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  exact h.le

#print axioms target_point

end CrowdSharp.Pareto
