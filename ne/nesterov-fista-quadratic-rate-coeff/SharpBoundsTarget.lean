import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Nesterov FISTA Accelerated Convergence Constant (V_K ≤ V₀ ⟹ f(x_K) − f* ≤ C · L R² / (K + 2)²) (`nesterov-fista-quadratic-rate-coeff`):
    Exact Beck-Teboulle / Nesterov FISTA rate prefactor C = 2 in f(x_K) - f* <= C * L * R^2 / (K + 2)^2. -/
def NesterovFistaQuadraticRateCoeffBound (C : ℝ) : Prop :=
  ∀ (K : ℕ) (L R tK gap : ℝ),
    0 < L → 0 ≤ R → 0 ≤ gap →
    (((K : ℝ) + 2) / 2 ≤ tK) →
    ((tK ^ 2) * gap ≤ (L / 2) * (R ^ 2)) →
    gap ≤ (C * L * (R ^ 2)) / (((K : ℝ) + 2) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : NesterovFistaQuadraticRateCoeffBound (2) := by
  intro K L R t gap hL hR hg ht hPot
  have h0 : 0 ≤ ((K:ℝ)+2)/2 := by positivity
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 ht 2) hg
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hs,hPot]
end SharpBounds

#print axioms SharpBounds.target_bound
