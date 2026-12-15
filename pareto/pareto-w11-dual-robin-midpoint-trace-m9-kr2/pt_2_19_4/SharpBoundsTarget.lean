import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m9-kr2`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m9-kr2`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 18]` with right stiffness `2`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 9) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (2 : ℝ) * (u 18) ^ 2 + (∑ j ∈ Finset.range 18, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (2) (19/4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  nlinarith only [
    sq_nonneg (u 0 - (1/19 : ℝ) * u 9),
    sq_nonneg (u 18 - (1/19 : ℝ) * u 9),
    sq_nonneg (u 1 - u 0 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 2 - u 1 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 3 - u 2 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 4 - u 3 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 5 - u 4 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 6 - u 5 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 7 - u 6 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 8 - u 7 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 9 - u 8 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 9 - u 10 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 10 - u 11 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 11 - u 12 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 12 - u 13 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 13 - u 14 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 14 - u 15 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 15 - u 16 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 16 - u 17 - (2/19 : ℝ) * u 9),
    sq_nonneg (u 17 - u 18 - (2/19 : ℝ) * u 9)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
