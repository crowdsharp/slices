import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-paley-zygmund-threshold-vs-tail-guarantee/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Mean-Fraction Threshold θ ∈ [0, 1) vs. Sharp Paley–Zygmund Anti-Concentration Factor (1 − θ)² (`pareto-paley-zygmund-threshold-vs-tail-guarantee`):
    2D mean-fraction threshold θ ∈ [0, 1) vs. sharp Paley–Zygmund prefactor (1 − θ)² Pareto frontier. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 ≤ x ∧ x < 1 ∧ 0 < y ∧
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    x ≤ θ ∧ y ≤ (1 - θ) ^ 2

theorem target_point : pareto_pred (3/7) (16/49) := by
  exact ⟨by norm_num, by norm_num, by norm_num, 3 / 7, by norm_num, by norm_num, le_rfl, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
