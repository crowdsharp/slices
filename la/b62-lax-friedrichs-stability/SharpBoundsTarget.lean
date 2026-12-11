import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SharpBounds

/-- Lax–Friedrichs von Neumann stability threshold: `∀ ν θ, |ν| ≤ C → (cos θ)^2 + ν^2 * (sin θ)^2 ≤ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ν θ : ℝ, |ν| ≤ C → (Real.cos θ) ^ 2 + ν ^ 2 * (Real.sin θ) ^ 2 ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro ν θ hν
  have hsqnu := pow_le_pow_left₀ (abs_nonneg ν) hν 2
  rw [sq_abs] at hsqnu
  have h := mul_nonneg (show 0≤1-ν^2 by linarith only [hsqnu]) (sq_nonneg (Real.sin θ))
  nlinarith only [h,Real.sin_sq_add_cos_sq θ]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
