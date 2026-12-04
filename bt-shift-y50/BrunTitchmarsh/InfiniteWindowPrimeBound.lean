import BrunTitchmarsh.InfiniteWindowBounds
import BrunTitchmarsh.OptimizedDenominator

/-! The infinite analytic window, attached to actual interval prime counts.
The origin condition x≥W is retained explicitly. -/
namespace BrunTitchmarsh

noncomputable def analyticLevel (y : ℝ) : ℝ := Real.sqrt (y / (129 / 20 : ℝ))

theorem analyticLevel_relation {y : ℝ} (hy : 0 ≤ y) :
    y = (129 / 20 : ℝ) * (analyticLevel y)^2 := by
  unfold analyticLevel
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem analyticLevel_large {y : ℝ} (hy : 64500000000000000 ≤ y) :
    100000000 ≤ analyticLevel y := by
  unfold analyticLevel
  apply Real.le_sqrt_of_sq_le
  norm_num
  linarith

theorem optimized_log_relation {W y : ℝ} (hW : 0 < W)
    (hy : y = (129 / 20 : ℝ) * W^2) :
    Real.log y = Real.log (129 / 20 : ℝ) + 2 * Real.log W := by
  rw [hy, Real.log_mul (by norm_num) (pow_ne_zero _ hW.ne'), Real.log_pow]
  norm_num

/-- The closed infinite-window bound before choosing the real level from y. -/
theorem primeCounting_infinite_window {W x y : ℝ} (hW : 100000000 ≤ W)
    (hx : W ≤ x) (hy : y = (129 / 20 : ℝ) * W^2) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 24213 / 10000) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hD : 0 < Real.log y + 24213 / 10000 := by
    have := Real.log_nonneg hy1
    linarith
  have hlog := optimized_log_relation hw0 hy
  have hlogc := log_645_upper
  have hLD : (Real.log y + 24213 / 10000) + 1 ≤
      2 * (Real.log W + 26427 / 10000) := by linarith
  have hp := primeCounting_infinite_window_envelope hW hx hy0
  have hp' : intervalPrimeCount x y ≤ y / (Real.log W + 26427 / 10000) +
      y / (2 * (Real.log W + 26427 / 10000)^2) := by
    convert hp using 1
    rw [hy]
    have hLne := (infinite_window_denominator_pos hW).ne'
    field_simp
    ring
  exact optimized_denominator_bound hy0 hD hLD hp'

/-- For all sufficiently long intervals with x beyond the chosen sieve level. -/
theorem primeCounting_large_far_origin {x y : ℝ} (hy : 64500000000000000 ≤ y)
    (hx : analyticLevel y ≤ x) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 24213 / 10000) :=
  primeCounting_infinite_window (analyticLevel_large hy) hx
    (analyticLevel_relation (by linarith))

/-- The manuscript's +2.42 denominator, strict on the proved infinite window. -/
theorem primeCounting_large_far_origin_strict {x y : ℝ} (hy : 64500000000000000 ≤ y)
    (hx : analyticLevel y ≤ x) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply (primeCounting_large_far_origin hy hx).trans_lt
  apply div_lt_div_of_pos_left (by linarith : 0 < 2 * y) (by linarith)
  norm_num

end BrunTitchmarsh
