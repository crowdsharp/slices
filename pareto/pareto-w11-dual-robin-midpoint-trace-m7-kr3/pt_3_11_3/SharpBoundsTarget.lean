import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m7-kr3`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m7-kr3`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 14]` with right stiffness `3`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 7) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (3 : ℝ) * (u 14) ^ 2 + (∑ j ∈ Finset.range 14, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (3) (11/3) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  nlinarith only [
    sq_nonneg (u 0 - u 7 / 22),
    sq_nonneg (u 14 - u 7 / 22),
    sq_nonneg (u 1 - u 0 - 3*u 7/22),
    sq_nonneg (u 2 - u 1 - 3*u 7/22),
    sq_nonneg (u 3 - u 2 - 3*u 7/22),
    sq_nonneg (u 4 - u 3 - 3*u 7/22),
    sq_nonneg (u 5 - u 4 - 3*u 7/22),
    sq_nonneg (u 6 - u 5 - 3*u 7/22),
    sq_nonneg (u 7 - u 6 - 3*u 7/22),
    sq_nonneg (u 7 - u 8 - 3*u 7/22),
    sq_nonneg (u 8 - u 9 - 3*u 7/22),
    sq_nonneg (u 9 - u 10 - 3*u 7/22),
    sq_nonneg (u 10 - u 11 - 3*u 7/22),
    sq_nonneg (u 11 - u 12 - 3*u 7/22),
    sq_nonneg (u 12 - u 13 - 3*u 7/22),
    sq_nonneg (u 13 - u 14 - 3*u 7/22)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
