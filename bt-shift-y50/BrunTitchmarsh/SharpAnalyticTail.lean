import BrunTitchmarsh.SharpAnalyticBounds
import BrunTitchmarsh.OriginTransfer

/-! Explicit all-origin +1.31 tail beginning at the retained finite bridge endpoint. -/
namespace BrunTitchmarsh

noncomputable def sharpAnalyticLevel (y : ℝ) : ℝ := Real.sqrt (y / 8)

theorem sharpAnalyticLevel_relation {y : ℝ} (hy : 0 ≤ y) :
    y = 8 * (sharpAnalyticLevel y)^2 := by
  unfold sharpAnalyticLevel
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem sharpAnalyticLevel_large {y : ℝ} (hy : 800000000 ≤ y) :
    10000 ≤ sharpAnalyticLevel y := by
  unfold sharpAnalyticLevel
  apply Real.le_sqrt_of_sq_le
  linarith

theorem sharpAnalyticLevel_le_sqrt {y : ℝ} (hy : 0 ≤ y) :
    sharpAnalyticLevel y ≤ Real.sqrt y := by
  unfold sharpAnalyticLevel
  apply Real.sqrt_le_sqrt
  linarith

theorem log_eight_upper : Real.log (8 : ℝ) ≤ 21 / 10 := by
  have h := Real.log_pow (2 : ℝ) 3
  norm_num at h
  have ht := log_two_upper
  linarith

theorem primeCounting_sharp_window {W x y : ℝ} (hW : 10000 ≤ W)
    (hx : W ≤ x) (hy : y = 8 * W^2) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 9 / 5) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hD : 0 < Real.log y + 9 / 5 := by
    have := Real.log_nonneg hy1
    linarith
  have hlog : Real.log y = Real.log 8 + 2 * Real.log W := by
    rw [hy, Real.log_mul (by norm_num) (pow_ne_zero _ hw0.ne'), Real.log_pow]
    norm_num
  have hLD : (Real.log y + 9 / 5) + 1 ≤ 2 * (Real.log W + 49 / 20) := by
    have ht := log_eight_upper
    linarith
  have hp := primeCounting_sharp_window_envelope hW hx hy0
  have hp' : intervalPrimeCount x y ≤ y / (Real.log W + 49 / 20) +
      y / (2 * (Real.log W + 49 / 20)^2) := by
    have hid : y / (2 * (Real.log W + 49 / 20)^2) =
        4 * W^2 / (Real.log W + 49 / 20)^2 := by
      rw [hy, div_mul_eq_div_div]
      ring
    rwa [hid]
  exact optimized_denominator_bound hy0 hD hLD hp'

theorem primeCounting_sharp_with_origin_error {x y : ℝ} (hy : 800000000 ≤ y) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 9 / 5) + sharpAnalyticLevel y := by
  have hW : 0 ≤ sharpAnalyticLevel y := Real.sqrt_nonneg _
  have hfar : ∀ z : ℝ, sharpAnalyticLevel y ≤ z →
      intervalPrimeCount z y ≤ 2 * y / (Real.log y + 9 / 5) :=
    fun _ hz => primeCounting_sharp_window (sharpAnalyticLevel_large hy) hz
      (sharpAnalyticLevel_relation (by linarith))
  by_cases hx : sharpAnalyticLevel y ≤ x
  · exact (hfar x hx).trans (le_add_of_nonneg_right hW)
  · exact (intervalPrimeCount_le_shifted hW (le_of_not_ge hx) (by linarith)).trans
      (add_le_add_right (hfar _ le_rfl) _)

theorem log_add_two_le_fourth_root {y : ℝ} (hy : 268435456 ≤ y) :
    Real.log y + 2 ≤ Real.sqrt (Real.sqrt y) / 4 := by
  have hy0 : 0 ≤ y := by linarith
  have hs : (16384 : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr : (128 : ℝ) ≤ Real.sqrt (Real.sqrt y) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrpos : 0 < Real.sqrt (Real.sqrt y) := by linarith
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt (Real.sqrt y) / 128 by positivity)
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 7
    norm_num at h
    exact h
  rw [Real.log_div hrpos.ne' (by norm_num), Real.log_sqrt (Real.sqrt_nonneg y),
    Real.log_sqrt hy0, h128] at hlog
  have ht := log_two_upper
  linarith

theorem sharp_origin_error_absorbed {y : ℝ} (hy : 800000000 ≤ y) :
    2 * y / (Real.log y + 9 / 5) + sharpAnalyticLevel y <
      2 * y / (Real.log y + 131 / 100) := by
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hD0 : 0 < Real.log y + 131 / 100 := by linarith
  have hD1 : 0 < Real.log y + 9 / 5 := by linarith
  have hprod0 := mul_pos hD0 hD1
  have hr := log_add_two_le_fourth_root (by linarith : 268435456 ≤ y)
  have hrsq := Real.sq_sqrt (Real.sqrt_nonneg y)
  have hr0 := Real.sqrt_nonneg (Real.sqrt y)
  have hprod : (Real.log y + 131 / 100) * (Real.log y + 9 / 5) ≤ Real.sqrt y / 16 := by
    nlinarith
  have hs := Real.sq_sqrt hy0
  have he : sharpAnalyticLevel y * ((Real.log y + 131 / 100) * (Real.log y + 9 / 5)) ≤ y / 16 := by
    have h := mul_le_mul (sharpAnalyticLevel_le_sqrt hy0) hprod hprod0.le (Real.sqrt_nonneg y)
    nlinarith
  have hsmall : sharpAnalyticLevel y < ((49 / 50 : ℝ) * y) /
      ((Real.log y + 131 / 100) * (Real.log y + 9 / 5)) := by
    apply (lt_div_iff₀ hprod0).mpr
    linarith
  have hid : 2 * y / (Real.log y + 131 / 100) - 2 * y / (Real.log y + 9 / 5) =
      ((49 / 50 : ℝ) * y) / ((Real.log y + 131 / 100) * (Real.log y + 9 / 5)) := by
    field_simp
    ring
  linarith

theorem primeCounting_sharp_analytic_tail {x y : ℝ} (hy : 800000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) :=
  (primeCounting_sharp_with_origin_error hy).trans_lt (sharp_origin_error_absorbed hy)

end BrunTitchmarsh
