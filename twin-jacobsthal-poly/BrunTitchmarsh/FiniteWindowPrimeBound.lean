import BrunTitchmarsh.FiniteWindowBounds
import BrunTitchmarsh.FiniteWindowAlgebra
import BrunTitchmarsh.InfiniteWindowPrimeBound

/-! A single bounded window covers both earlier manuscript analytic windows. -/
namespace BrunTitchmarsh

noncomputable def finiteAnalyticLevel (y : ℝ) : ℝ := Real.sqrt (y / (162 / 25 : ℝ))

theorem finiteAnalyticLevel_relation {y : ℝ} (hy : 0 ≤ y) :
    y = (162 / 25 : ℝ) * (finiteAnalyticLevel y)^2 := by
  unfold finiteAnalyticLevel
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem finiteAnalyticLevel_bounds {y : ℝ} (hy : 162000000000000 ≤ y)
    (hy' : y ≤ 64800000000000000) :
    5000000 ≤ finiteAnalyticLevel y ∧ finiteAnalyticLevel y ≤ 100000000 := by
  unfold finiteAnalyticLevel
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · norm_num; linarith

theorem finiteAnalyticLevel_le_analyticLevel {y : ℝ} (hy : 0 ≤ y) :
    finiteAnalyticLevel y ≤ analyticLevel y := by
  unfold finiteAnalyticLevel analyticLevel
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left hy (by norm_num) (by norm_num)

theorem primeCounting_finite_window {W x y : ℝ} (hW : 5000000 ≤ W)
    (hW' : W ≤ 100000000) (hx : W ≤ x) (hy : y = (162 / 25 : ℝ) * W^2) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 1213 / 500) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hD : 0 < Real.log y + 1213 / 500 := by
    have := Real.log_nonneg hy1
    linarith
  have hlog : Real.log y = Real.log (162 / 25 : ℝ) + 2 * Real.log W := by
    rw [hy, Real.log_mul (by norm_num) (pow_ne_zero _ hw0.ne'), Real.log_pow]
    norm_num
  have hlogc := log_648_upper
  have hLD : (Real.log y + 1213 / 500) + 1 ≤
      2 * (Real.log W + 26361 / 10000) + 1 / (44 : ℝ) := by linarith
  have hp := primeCounting_finite_window_envelope hW hx hy0
  have hp' : intervalPrimeCount x y ≤ y / (Real.log W + 26361 / 10000) +
      y / (2 * (Real.log W + 26361 / 10000)^2) := by
    convert hp using 1
    rw [hy]
    rw [div_mul_eq_div_div]
    ring
  exact optimized_denominator_with_cap hy0 (finite_window_denominator_pos hW) hD
    (finite_window_denominator_cap hW hW') hLD hp'

theorem primeCounting_bounded_analytic_range {x y : ℝ} (hy : 162000000000000 ≤ y)
    (hy' : y ≤ 64800000000000000) (hx : finiteAnalyticLevel y ≤ x) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 1213 / 500) :=
  primeCounting_finite_window (finiteAnalyticLevel_bounds hy hy').1
    (finiteAnalyticLevel_bounds hy hy').2 hx (finiteAnalyticLevel_relation (by linarith))

/-- Continuous analytic coverage, with the earlier origin restriction retained. -/
theorem primeCounting_analytic_far_origin {x y : ℝ} (hy : 162000000000000 ≤ y)
    (hx : analyticLevel y ≤ x) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 24213 / 10000) := by
  by_cases hu : y ≤ 64800000000000000
  · apply (primeCounting_bounded_analytic_range hy hu
      ((finiteAnalyticLevel_le_analyticLevel (by linarith)).trans hx)).trans
    apply div_le_div_of_nonneg_left (by linarith) _ (by norm_num)
    have := Real.log_nonneg (show 1 ≤ y by linarith)
    linarith
  · exact primeCounting_large_far_origin (by linarith) hx

theorem primeCounting_analytic_far_origin_strict {x y : ℝ} (hy : 162000000000000 ≤ y)
    (hx : analyticLevel y ≤ x) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply (primeCounting_analytic_far_origin hy hx).trans_lt
  apply div_lt_div_of_pos_left (by linarith : 0 < 2 * y) (by linarith)
  norm_num

end BrunTitchmarsh
