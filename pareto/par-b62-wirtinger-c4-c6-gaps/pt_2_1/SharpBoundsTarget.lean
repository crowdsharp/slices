import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b62-wirtinger-c4-c6-gaps`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Discrete Wirtinger Spectral Gap Frontier: C₄ Gap c₁ vs. C₆ Gap c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ x0 x1 x2 x3 : ℝ, x0 + x1 + x2 + x3 = 0 →
    c1 * (x0^2 + x1^2 + x2^2 + x3^2) ≤ (x1-x0)^2 + (x2-x1)^2 + (x3-x2)^2 + (x0-x3)^2) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, x0 + x1 + x2 + x3 + x4 + x5 = 0 →
    c2 * (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) ≤
      (x1-x0)^2 + (x2-x1)^2 + (x3-x2)^2 + (x4-x3)^2 + (x5-x4)^2 + (x0-x5)^2)

theorem target_point : pareto_pred (2) (1) := by
  constructor
  · intro a b c d hs
    have hzero : (a+c)*(a+b+c+d) = 0 := by rw [hs,mul_zero]
    nlinarith only [hzero,sq_nonneg (a+c)]
  · intro a b c d e f hs
    have hzero : (a+c+e)*(a+b+c+d+e+f) = 0 := by rw [hs,mul_zero]
    nlinarith only [hzero,sq_nonneg (a+c+e),sq_nonneg (a+d),sq_nonneg (c+f),sq_nonneg (e+b)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
