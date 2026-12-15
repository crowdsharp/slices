import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m3-kr4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m3-kr4`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 6]` with right stiffness `4`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 3) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (4 : ℝ) * (u 6) ^ 2 + (∑ j ∈ Finset.range 6, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (4) (13/8) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  nlinarith only [
    sq_nonneg (u 0 - u 3 / 13),
    sq_nonneg (u 6 - u 3 / 13),
    sq_nonneg (u 1 - u 0 - 4*u 3/13),
    sq_nonneg (u 2 - u 1 - 4*u 3/13),
    sq_nonneg (u 3 - u 2 - 4*u 3/13),
    sq_nonneg (u 3 - u 4 - 4*u 3/13),
    sq_nonneg (u 4 - u 5 - 4*u 3/13),
    sq_nonneg (u 5 - u 6 - 4*u 3/13)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
