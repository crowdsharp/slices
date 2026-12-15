import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (alpha beta : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w9-cubic-young-fenchel-split-k40`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-cubic-young-fenchel-split-k40`): Cubic Young–Fenchel absorption trade-off
    `40 x y² ≤ alpha x³ + beta y³` for all `x, y ≥ 0`. -/
def pareto_pred (alpha beta : ℝ) : Prop :=
  0 < alpha ∧ 0 < beta ∧ ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → (40 : ℝ) * x * (y ^ 2) ≤ alpha * (x ^ 3) + beta * (y ^ 3)

theorem target_point : pareto_pred (40/3) (80/3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x y hx hy
  have h := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith only [hx,hy])
  nlinarith only [h]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
