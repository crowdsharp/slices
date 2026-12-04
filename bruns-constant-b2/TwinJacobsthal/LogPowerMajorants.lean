import TwinJacobsthal.ContourKernelTails
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace TwinJacobsthal
noncomputable section

theorem log_le_four_quarter_power {x : ℝ} (hx : 1≤x) :
    Real.log x ≤ 4*x^(1/4:ℝ) := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/4:ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

theorem log_le_eight_eighth_power {x : ℝ} (hx : 1≤x) :
    Real.log x ≤ 8*x^(1/8:ℝ) := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/8:ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

theorem log_sq_le_sixtyfour_quarter_power {x : ℝ} (hx : 1≤x) :
    (Real.log x)^2 ≤ 64*x^(1/4:ℝ) := by
  have hx0 : 0≤x := by linarith
  have h := log_le_eight_eighth_power hx
  have hlog := Real.log_nonneg hx
  have hr := Real.rpow_nonneg hx0 (1/8:ℝ)
  have he : (x^(1/8:ℝ))^2=x^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  nlinarith [sq_nonneg (8*x^(1/8:ℝ)-Real.log x)]

theorem abs_log_le_four_quarter_power {x : ℝ} (hx : 1≤x) :
    |Real.log x| ≤ 4*x^(1/4:ℝ) := by
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  exact log_le_four_quarter_power hx

/-- A polynomial in the logarithm; the argument is positive in the analytic applications. -/
def contourLogPolynomial (a b c x : ℝ) : ℝ :=
  a*(Real.log x)^2+b*Real.log x+c

end
end TwinJacobsthal
