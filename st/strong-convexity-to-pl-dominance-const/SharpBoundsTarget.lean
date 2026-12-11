import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Strong-Convexity-to-PL Gradient Dominance Multiplier (‖∇f(x)‖₂² ≥ C · μ (f(x) − f*)) (`strong-convexity-to-pl-dominance-const`):
    Exact sharp multiplier C = 2 in ||grad f||^2 >= C * mu * (f - f*) for mu-strongly convex functions. -/
def StrongConvexityToPlDominanceConstBound (C : ℝ) : Prop :=
  ∀ (μ fx f_star g : ℝ),
    0 < μ → fx ≥ f_star →
    (∀ y : ℝ, f_star ≥ fx + g * y + (μ / 2) * (y ^ 2) → False) ∨
    (∀ y_star : ℝ, f_star ≥ fx + g * y_star + (μ / 2) * (y_star ^ 2) → C * μ * (fx - f_star) ≤ g ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : StrongConvexityToPlDominanceConstBound (2) := by
  intro μ f z g hp hf
  right
  intro y h
  nlinarith only [sq_nonneg (g+μ*y),mul_le_mul_of_nonneg_left h hp.le]
end SharpBounds

#print axioms SharpBounds.target_bound
