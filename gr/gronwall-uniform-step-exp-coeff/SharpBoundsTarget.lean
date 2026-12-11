import Mathlib.Analysis.Complex.Exponential

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Discrete Grönwall Uniform Step Exponent (1 + h)^n ≤ exp(C · n · h) (`gronwall-uniform-step-exp-coeff`):
    Sharp exponent multiplier C = 1 in (1 + h)^n ≤ exp(C n h). -/
def GronwallUniformStepExpCoeffBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : ℝ), 0 ≤ h → (1 + h) ^ n ≤ Real.exp (C * (n : ℝ) * h)

end SharpBounds

namespace SharpBounds
theorem target_bound : GronwallUniformStepExpCoeffBound (1) := by
  intro n h hh
  rw [one_mul,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one hh) (by simpa [add_comm] using Real.add_one_le_exp h) n
end SharpBounds

#print axioms SharpBounds.target_bound
