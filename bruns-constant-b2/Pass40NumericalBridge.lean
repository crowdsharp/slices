import TwinBrunSieve.VaalerPartition
import Mathlib.Tactic.NormNum

namespace TwinBrunSieve.Certificate40
open MeasureTheory Set
open scoped BigOperators

/-- Integer floor division provides a lower real quotient, including negative numerators. -/
theorem floor_div_lower (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

/-- The generator's signed ceiling formula rounds upwards. -/
theorem ceil_div_upper (a b : ℤ) (hb : 0 < b) :
    (a : ℝ)/(b : ℝ) ≤ ((-((-a)/b) : ℤ) : ℝ) := by
  have h := floor_div_lower (-a) b hb
  push_cast at *
  rw [neg_div] at h
  linarith

/-- Scaling commutes with finite summation, without a floating-point operation. -/
theorem scaled_sum {n : ℕ} (u : ℕ → ℤ) (s : ℝ) :
    (∑ k ∈ Finset.range n, (u k : ℝ)/s) = ((∑ k ∈ Finset.range n,u k : ℤ) : ℝ)/s := by
  simp only [Int.cast_sum, Finset.sum_div]

/-- The stored initial upper integer agrees exactly with the 10,000-cell mesh. -/
theorem stored_initial_cell :
    -2*vaalerUniformPoint 9999 0 = ((-100000000000000 : ℤ) : ℝ)/(10^18 : ℝ) := by
  norm_num [vaalerUniformPoint]

end TwinBrunSieve.Certificate40

