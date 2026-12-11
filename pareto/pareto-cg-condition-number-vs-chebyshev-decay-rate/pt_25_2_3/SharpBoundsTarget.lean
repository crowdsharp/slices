/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-cg-condition-number-vs-chebyshev-decay-rate/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — SPD Condition Number κ vs. Conjugate Gradient Asymptotic Chebyshev Decay Factor (√κ − 1) / (√κ + 1) (`pareto-cg-condition-number-vs-chebyshev-decay-rate`):
    2D condition number κ vs. per-step CG Chebyshev decay factor (√κ − 1)/(√κ + 1) across κ ∈ [4, 25]. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 0 < y ∧ y < 1 ∧
  ∃ κ : ℝ, 4 ≤ κ ∧ κ ≤ 25 ∧
    x ≤ κ ∧
    (Real.sqrt κ - 1) / (Real.sqrt κ + 1) ≤ y

theorem target_point : pareto_pred 25 (2/3) := by
  refine ⟨by norm_num,by norm_num,by norm_num,25,by norm_num,by norm_num,by norm_num,?_⟩
  have h : Real.sqrt 25 = 5 := by
    rw [show (25:ℝ)=5^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
