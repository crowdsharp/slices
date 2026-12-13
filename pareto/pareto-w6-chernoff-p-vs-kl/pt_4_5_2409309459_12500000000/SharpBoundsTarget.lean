import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-chernoff-p-vs-kl`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Deviation p vs. Binary KL Exponent D_KL(p ‖ 1/2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0.5 < x ∧ 0 ≤ y ∧ ∃ p ∈ ({(3 / 5 : ℝ), (3 / 4 : ℝ), (4 / 5 : ℝ)} : Finset ℝ), p ≤ x ∧ y ≤ p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))

theorem target_point : pareto_pred (4/5) (2409309459/12500000000) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, (4/5:ℝ), by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], by norm_num, ?_⟩
  have hlower := Real.sum_range_le_log_div (x := (3/13:ℝ)) (by norm_num) (by norm_num) 10
  have series_arg_hlower : (1 + (3/13:ℝ)) / (1 - (3/13:ℝ)) = (8/5:ℝ) := by norm_num
  rw [series_arg_hlower] at hlower
  norm_num [Finset.sum_range_succ] at hlower
  have hupper := Real.log_div_le_sum_range_add (x := (3/7:ℝ)) (by norm_num) (by norm_num) 12
  have series_arg_hupper : (1 + (3/7:ℝ)) / (1 - (3/7:ℝ)) = (5/2:ℝ) := by norm_num
  rw [series_arg_hupper] at hupper
  norm_num [Finset.sum_range_succ] at hupper
  have hlog : Real.log (2/5:ℝ) = -Real.log (5/2:ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  norm_num1
  change (2409309459/12500000000:ℝ) ≤ (4/5:ℝ) * Real.log (8/5:ℝ) +
    (1/5:ℝ) * Real.log (2/5:ℝ)
  rw [hlog]
  linarith only [hlower,hupper]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
