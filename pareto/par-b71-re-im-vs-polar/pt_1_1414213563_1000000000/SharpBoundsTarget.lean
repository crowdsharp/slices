import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Complex Coordinate vs. Polar Bound Frontier: |Re z|/‖z‖ (c₁) vs. (|Re z|+|Im z|)/‖z‖ (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ z : ℂ, |z.re| ≤ c1 * ‖z‖ ∧ |z.re| + |z.im| ≤ c2 * ‖z‖

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1) (1414213563 / 1000000000) := by
  refine ⟨by norm_num, by norm_num, fun z => ⟨by simpa using Complex.abs_re_le_norm z, ?_⟩⟩
  have h := z.sq_norm
  simp only [Complex.normSq_apply] at h
  have hsq : (|z.re|+|z.im|)^2 ≤ 2*‖z‖^2 := by
    nlinarith [sq_nonneg (|z.re|-|z.im|), sq_abs z.re, sq_abs z.im]
  have hc : (2 : ℝ) ≤ (1414213563 / 1000000000)^2 := by norm_num
  have hu := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)
  have hl : (|z.re|+|z.im|)^2 ≤ ((1414213563 / 1000000000)*‖z‖)^2 := by
    rw [mul_pow]
    exact hsq.trans hu
  have hp : 0 ≤ (1414213563 / 1000000000 : ℝ)*‖z‖ := by positivity
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hp).mp hl

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
