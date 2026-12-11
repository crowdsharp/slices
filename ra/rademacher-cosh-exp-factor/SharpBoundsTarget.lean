import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Rademacher cosh(x) ≤ exp(C · x²) Sub-Gaussian Exponent (`rademacher-cosh-exp-factor`):
    Exact sharp variance-proxy constant 1/2 in cosh(x) ≤ exp(C x²). -/
def RademacherCoshExpFactorBound (C : ℝ) : Prop :=
  ∀ x : ℝ, (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (C * (x ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : RademacherCoshExpFactorBound (1/2) := by
  intro x
  rw [show (1/2:ℝ)*x^2=x^2/2 by ring]
  simpa only [Real.cosh_eq] using Real.cosh_le_exp_half_sq x
end SharpBounds

#print axioms SharpBounds.target_bound
