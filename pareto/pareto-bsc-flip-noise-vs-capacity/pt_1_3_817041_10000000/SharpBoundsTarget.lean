/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-bsc-flip-noise-vs-capacity/ -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Binary Symmetric Channel Bit-Flip Crossover p vs. Shannon Capacity 1 − H₂(p) (`pareto-bsc-flip-noise-vs-capacity`):
    2D bit-flip noise p vs. Shannon channel capacity 1 − H₂(p) Pareto frontier. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < (1 / 2 : ℝ) ∧ 0 < y ∧
  ∃ p : ℝ, 0 < p ∧ p < (1 / 2 : ℝ) ∧
    x ≤ p ∧
    y ≤ 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

theorem target_point : pareto_pred (1 / 3) (817041 / 10000000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 1 / 3, by norm_num, by norm_num, le_rfl, ?_⟩
  have hq : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_three_lt_d9
  have h' := Real.log_two_gt_d9
  rw [hq, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (show (2 : ℝ) ≠ 0 by norm_num) (by norm_num), Real.log_one, zero_sub]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ h₂).2
  linarith

#print axioms target_point

end CrowdSharp.Pareto
