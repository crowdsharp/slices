import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-robin-stiffness-vs-trace-n3-w1`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-robin-stiffness-vs-trace-n3-w1`): Robin boundary spring stiffness `kap` vs. discrete H¹ trace constant `tr_c`
    on an `3`-element mesh with interior diffusivity `1`. -/
def pareto_pred (kap tr_c : ℝ) : Prop :=
  0 < kap ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 3) ^ 2 ≤ tr_c * (kap * (u 0) ^ 2 + (1 : ℝ) * (∑ j ∈ Finset.range 3, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (1) (4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  norm_num [Finset.sum_range_succ]
  nlinarith only [sq_nonneg ((u 0) - (u 1 - u 0)), sq_nonneg ((u 0) - (u 2 - u 1)), sq_nonneg ((u 0) - (u 3 - u 2)), sq_nonneg ((u 1 - u 0) - (u 2 - u 1)), sq_nonneg ((u 1 - u 0) - (u 3 - u 2)), sq_nonneg ((u 2 - u 1) - (u 3 - u 2))]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
