import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b71-sin-vs-cos-strip`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Complex Trig Strip Growth Frontier: sin/cosh (c₁) vs. cos/cosh (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ x y : ℝ,
    Real.sqrt ((Real.sin x)^2 + (Real.sinh y)^2) ≤ c1 * Real.cosh y ∧
    Real.sqrt ((Real.cos x)^2 + (Real.sinh y)^2) ≤ c2 * Real.cosh y

theorem target_point : pareto_pred (1) (1) := by
  refine ⟨zero_lt_one, zero_lt_one, ?_⟩
  intro x y
  have hyp := Real.cosh_sq_sub_sinh_sq y
  have trig := Real.sin_sq_add_cos_sq x
  have hc := (Real.cosh_pos y).le
  rw [one_mul]
  constructor
  · refine Real.sqrt_le_iff.2 ⟨hc, ?_⟩
    nlinarith [sq_nonneg (Real.cos x)]
  · refine Real.sqrt_le_iff.2 ⟨hc, ?_⟩
    nlinarith [sq_nonneg (Real.sin x)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
