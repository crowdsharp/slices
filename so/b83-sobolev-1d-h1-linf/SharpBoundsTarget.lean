import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Sharp 1D Sobolev `H¹(ℝ) ↪ L^∞(ℝ)` constant `1 / Real.sqrt 2 ≤ C` via AM–GM on `e^{-|x|}`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ C * Real.sqrt (a ^ 2 + b ^ 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (707106782 / 1000000000) := by
  intro a b ha hb
  have h : a*b ≤ (1/2:ℝ)*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have hc : Real.sqrt (1/2) ≤ (707106782:ℝ)/1000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    _ ≤ Real.sqrt ((1/2:ℝ)*(a^2+b^2)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (1/2)*Real.sqrt (a^2+b^2) := Real.sqrt_mul (by norm_num) _
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

end SharpBounds

#print axioms SharpBounds.target_bound
