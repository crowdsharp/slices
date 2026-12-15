import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (mu lam : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w9-bilinear-smoothness-tradeoff-22-1`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-bilinear-smoothness-tradeoff-22-1`): Trade-off between primal weight `mu` and dual weight `lam`
    in the multi-edge bilinear congestion inequality `∑ (22) x_e y_e ≤ (1) (lam ∑ y_e² + mu ∑ x_e²)`. -/
def pareto_pred (mu lam : ℝ) : Prop :=
  0 < mu ∧ 0 < lam ∧ ∀ (m : ℕ) (x y : Fin m → ℝ),
    (∑ e : Fin m, (22 : ℝ) * x e * y e) ≤
      (1 : ℝ) * (lam * (∑ e : Fin m, (y e) ^ 2) + mu * (∑ e : Fin m, (x e) ^ 2))

theorem target_point : pareto_pred (1) (121) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m x y
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (x i - (11 : ℝ) * y i)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
