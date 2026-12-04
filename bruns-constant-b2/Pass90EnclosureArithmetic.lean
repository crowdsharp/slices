import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TwinBrunSieve.Certificate90Vaaler

/-- Convert the certified integer grid endpoints and a squared-pi enclosure to a bound for c. -/
theorem constant_interval_of_grid_arithmetic {P c : ℝ}
    (hP₁ : (3.14159265358979323846 : ℝ)^2 ≤ P)
    (hP₂ : P ≤ (3.14159265358979323847 : ℝ)^2)
    (h₁ : -(32901476616:ℝ)/10^10 ≤ 1+P*(c-4/3))
    (h₂ : 1+P*(c-4/3) ≤ -(32895886397:ℝ)/10^10) :
    (89865049 : ℝ)/10^8 < c ∧ c < (89870714 : ℝ)/10^8 := by
  have hp : 0 ≤ P := (sq_nonneg _).trans hP₁
  constructor
  · by_contra! hc
    have ha := mul_le_mul_of_nonneg_left (sub_le_sub_right hc (4/3)) hp
    have hb := mul_le_mul_of_nonpos_right hP₁ (by norm_num : (89865049:ℝ)/10^8-4/3 ≤ 0)
    linarith only [h₁,ha,hb]
  · by_contra! hc
    have ha := mul_le_mul_of_nonneg_left (sub_le_sub_right hc (4/3)) hp
    have hb := mul_le_mul_of_nonpos_right hP₂ (by norm_num : (89870714:ℝ)/10^8-4/3 ≤ 0)
    linarith only [h₂,ha,hb]
end TwinBrunSieve.Certificate90Vaaler
