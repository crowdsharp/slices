import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SharpBounds

/-- Minimum Fundamental Unit ε_d > 1 Across All Real Quadratic Fields ℚ(√d): Golden Ratio (1 + √5)/2 (`min_{d >= 5 fundamental real disc} (t + u*sqrt(d))/2 = (1 + sqrt(5))/2 >= C  (1.618033...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (Δ t u : ℕ), 5 ≤ Δ → 1 ≤ t → 1 ≤ u → ((t : ℤ) ^ 2 - (Δ : ℤ) * (u : ℤ) ^ 2 = 4 ∨ (t : ℤ) ^ 2 - (Δ : ℤ) * (u : ℤ) ^ 2 = -4) → C ≤ ((t : ℝ) + (u : ℝ) * Real.sqrt (Δ : ℝ)) / 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1618033988749894848/1000000000000000000 : ℝ) := by
  intro D t u hD ht hu _
  have hD' : (5 : ℝ) ≤ D := by exact_mod_cast hD
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h5 := Real.sqrt_le_sqrt hD'
  have hm := mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg (D : ℝ))
  have hlow : (2.236067977499789696 : ℝ) ≤ Real.sqrt 5 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
