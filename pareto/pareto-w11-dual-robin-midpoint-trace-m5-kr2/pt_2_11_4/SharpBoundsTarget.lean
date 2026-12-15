import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m5-kr2`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m5-kr2`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 10]` with right stiffness `2`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 5) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (2 : ℝ) * (u 10) ^ 2 + (∑ j ∈ Finset.range 10, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (2) (11/4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  nlinarith only [
    sq_nonneg (u 0 - (1/11 : ℝ) * u 5),
    sq_nonneg (u 10 - (1/11 : ℝ) * u 5),
    sq_nonneg (u 1 - u 0 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 2 - u 1 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 3 - u 2 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 4 - u 3 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 5 - u 4 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 5 - u 6 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 6 - u 7 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 7 - u 8 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 8 - u 9 - (2/11 : ℝ) * u 5),
    sq_nonneg (u 9 - u 10 - (2/11 : ℝ) * u 5)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
