import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (reg_lam dual_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-ridge-conjugate-reg-vs-dual-18-7`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-ridge-conjugate-reg-vs-dual-18-7`): Trade-off between quadratic step regularizer `reg_lam`
    and dual gradient-norm bound `dual_c` at coupling slope `18/7`. -/
def pareto_pred (reg_lam dual_c : ℝ) : Prop :=
  0 < reg_lam ∧ 0 < dual_c ∧ ∀ (d : ℕ) (g s : Fin d → ℝ),
    -dual_c * (∑ i : Fin d, (g i) ^ 2) ≤ ((18 : ℝ) / (7 : ℝ)) * (∑ i : Fin d, g i * s i) + reg_lam * (∑ i : Fin d, (s i) ^ 2)

theorem target_point : pareto_pred (1) (81/49) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d g s
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (7 * s i + (9 : ℝ) * g i)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
