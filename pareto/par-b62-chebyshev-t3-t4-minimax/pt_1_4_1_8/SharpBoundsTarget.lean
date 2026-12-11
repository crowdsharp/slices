import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Chebyshev Monic Minimax Norm Frontier: Cubic c₁ vs. Quartic c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |x ^ 3 - (3 : ℝ) / 4 * x| ≤ c1 ∧ |x ^ 4 - x ^ 2 + (1 : ℝ) / 8| ≤ c2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1/4 : ℝ) (1/8 : ℝ) := by
  intro x hlo hhi
  have h₁ : 0 ≤ (x+1)*(x-1/2)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h₂ : 0 ≤ (1-x)*(x+1/2)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h₃ : 0 ≤ (x^2-1/2)^2 := sq_nonneg _
  have hx : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have h₄ : 0 ≤ x^2*(1-x^2) := mul_nonneg (sq_nonneg _) hx
  constructor
  · apply abs_le.mpr
    exact ⟨by nlinarith only [h₁],by nlinarith only [h₂]⟩
  · apply abs_le.mpr
    exact ⟨by nlinarith only [h₃],by nlinarith only [h₄]⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
