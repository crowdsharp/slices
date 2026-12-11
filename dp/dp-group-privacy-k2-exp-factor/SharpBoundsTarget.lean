import Mathlib.Analysis.Complex.Exponential

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Pure ε-DP Distance-2 Group Privacy Exponent Multiplier (`dp-group-privacy-k2-exp-factor`):
    Sharp distance-2 group-privacy exponent multiplier C = 2 for pure ε-DP. -/
def DpGroupPrivacyK2ExpFactorBound (C : ℝ) : Prop :=
  ∀ (ε p0 p1 p2 : ℝ),
    0 ≤ ε → 0 ≤ p0 → 0 ≤ p1 → 0 ≤ p2 →
    p0 ≤ Real.exp ε * p1 → p1 ≤ Real.exp ε * p2 →
    p0 ≤ Real.exp (C * ε) * p2

end SharpBounds

namespace SharpBounds
theorem target_bound : DpGroupPrivacyK2ExpFactorBound (2) := by
  intro e p q r _ _ _ _ hp hq
  rw [two_mul,Real.exp_add,mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
end SharpBounds

#print axioms SharpBounds.target_bound
