import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Spherical law of cosines upper bound: `cos a * cos b + sin a * sin b * cos γ ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b γ : ℝ, Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro a b g
  by_cases h : 0 ≤ Real.sin a*Real.sin b
  · have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one g) h
    have h2 := Real.cos_le_one (a-b)
    rw [Real.cos_sub] at h2
    linarith
  · have h1 := mul_le_mul_of_nonpos_left (Real.neg_one_le_cos g) (le_of_not_ge h)
    have h2 := Real.cos_le_one (a+b)
    rw [Real.cos_add] at h2
    linarith
end SharpBounds

#print axioms SharpBounds.target_bound
