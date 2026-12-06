import BrunTitchmarsh.ReducedAnalyticThreshold

/-! An explicit analytic bridge for the +2.315 bound. -/
namespace BrunTitchmarsh

theorem sqrt_ge_353 {W : ℝ} (hW : 125000 ≤ W) : 353 ≤ Real.sqrt W := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem normalizedJ_shifted_window {W : ℝ} (hW : 125000 ≤ W) :
    Real.log W + 64771 / 25000 ≤ normalizedJ W := by
  have h := jSum_210_improved_normalized_lower (X := W) (by linarith)
  have hs := sqrt_ge_353 hW
  have he : (609 / 32 : ℝ) / Real.sqrt W ≤ (609 / 11296 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt W)).mpr
    linarith
  change Real.log W + 2644763933085 / 1000000000000 - (609 / 32 : ℝ) / Real.sqrt W < normalizedJ W at h
  linarith

theorem normalizedUpsilon_shifted_window {W : ℝ} (hW : 125000 ≤ W) :
    normalizedUpsilon W ≤ (52301 / 50000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith
  have h := (abs_le.mp (upsilonSum_210_error_certified hW0)).2
  have hs := sqrt_ge_353 hW
  have hsq := Real.sq_sqrt hW0
  have hroot : 353 * Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (show 0 ≤ Real.sqrt W - 353 by linarith)]
  have hr := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW0
  unfold normalizedUpsilon
  norm_num at hr
  nlinarith

theorem shifted_window_denominator_pos {W : ℝ} (hW : 125000 ≤ W) :
    0 < Real.log W + 64771 / 25000 := by
  have := Real.log_nonneg (show 1 ≤ W by linarith)
  linarith

theorem shifted_window_denominator_cap {W : ℝ} (hW : 125000 ≤ W)
    (hW' : W ≤ 3000000) : 2 * (Real.log W + 64771 / 25000) + 1 ≤ 37 := by
  have hlog : Real.log W ≤ Real.log ((2 : ℝ)^22) :=
    Real.log_le_log (by linarith) (by norm_num; linarith)
  rw [Real.log_pow] at hlog
  have ht := log_two_upper
  norm_num at hlog
  linarith

theorem log_663_upper : Real.log (663 / 100 : ℝ) ≤ (189161 / 100000 : ℝ) := by
  have hs := (logSeries_bounds (q := 263 / 1063) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have heq : Real.log (663 / 100 : ℝ) = 2 * Real.log 2 + Real.log (663 / 400 : ℝ) := by
    have h4 := Real.log_pow (2 : ℝ) 2
    norm_num at h4
    rw [← h4, ← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hrat : (2 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (263 / 1063) 12 + logSeriesError (263 / 1063) 12 ≤ 189161 / 100000 := by
    norm_num [logSeries, logSeriesError, Finset.sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

theorem primeCounting_shifted_window_envelope {W x y : ℝ} (hW : 125000 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / (Real.log W + 64771 / 25000) +
      (663 / 200 : ℝ) * W^2 / (Real.log W + 64771 / 25000)^2 := by
  have h := primeCounting_analytic_transfer (by linarith : 7 ≤ W) hx hy
    (shifted_window_denominator_pos hW) (normalizedJ_shifted_window hW)
    (normalizedUpsilon_shifted_window hW)
  apply h.trans
  apply add_le_add_right
  have hn : 0 ≤ W^2 / (Real.log W + 64771 / 25000)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ((106 / 35 : ℝ) * (52301 / 50000)^2) *
        (W^2 / (Real.log W + 64771 / 25000)^2) := by rw [div_pow]; ring
    _ ≤ (663 / 200 : ℝ) * (W^2 / (Real.log W + 64771 / 25000)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

noncomputable def shiftedAnalyticLevel (y : ℝ) : ℝ := Real.sqrt (y / (663 / 100 : ℝ))

theorem shiftedAnalyticLevel_relation {y : ℝ} (hy : 0 ≤ y) :
    y = (663 / 100 : ℝ) * (shiftedAnalyticLevel y)^2 := by
  unfold shiftedAnalyticLevel
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem shiftedAnalyticLevel_bounds {y : ℝ} (hy : 103593750000 ≤ y)
    (hy' : y ≤ 59670000000000) :
    125000 ≤ shiftedAnalyticLevel y ∧ shiftedAnalyticLevel y ≤ 3000000 := by
  unfold shiftedAnalyticLevel
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · norm_num; linarith

theorem shiftedAnalyticLevel_le_sqrt {y : ℝ} (hy : 0 ≤ y) :
    shiftedAnalyticLevel y ≤ Real.sqrt y := by
  unfold shiftedAnalyticLevel
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 663 / 100)).mpr
  nlinarith

theorem primeCounting_shifted_analytic_window {W x y : ℝ} (hW : 125000 ≤ W)
    (hW' : W ≤ 3000000) (hx : W ≤ x) (hy : y = (663 / 100 : ℝ) * W^2) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 2317 / 1000) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hD : 0 < Real.log y + 2317 / 1000 := by
    have := Real.log_nonneg hy1
    linarith
  have hlog : Real.log y = Real.log (663 / 100 : ℝ) + 2 * Real.log W := by
    rw [hy, Real.log_mul (by norm_num) (pow_ne_zero _ hw0.ne'), Real.log_pow]
    norm_num
  have hlogc := log_663_upper
  have hLD : (Real.log y + 2317 / 1000) + 1 ≤
      2 * (Real.log W + 64771 / 25000) + 1 / (37 : ℝ) := by linarith
  have hp := primeCounting_shifted_window_envelope hW hx hy0
  have hp' : intervalPrimeCount x y ≤ y / (Real.log W + 64771 / 25000) +
      y / (2 * (Real.log W + 64771 / 25000)^2) := by
    convert hp using 1
    rw [hy]
    rw [div_mul_eq_div_div]
    ring
  exact optimized_denominator_with_cap hy0 (shifted_window_denominator_pos hW) hD
    (shifted_window_denominator_cap hW hW') hLD hp'

theorem primeCounting_shifted_analytic_with_error {x y : ℝ} (hy : 103593750000 ≤ y)
    (hy' : y ≤ 59670000000000) :
    intervalPrimeCount x y ≤ 2*y/(Real.log y+2317/1000)+shiftedAnalyticLevel y := by
  have hW := shiftedAnalyticLevel_bounds hy hy'
  have hf : ∀ x : ℝ, shiftedAnalyticLevel y ≤ x →
      intervalPrimeCount x y ≤ 2*y/(Real.log y+2317/1000) := fun x hx =>
    primeCounting_shifted_analytic_window hW.1 hW.2 hx
      (shiftedAnalyticLevel_relation (by linarith))
  have hW0 : 0 ≤ shiftedAnalyticLevel y := Real.sqrt_nonneg _
  by_cases hx : shiftedAnalyticLevel y ≤ x
  · exact (hf x hx).trans (le_add_of_nonneg_right hW0)
  · exact (intervalPrimeCount_le_shifted hW0 (le_of_not_ge hx) (by linarith)).trans
      (add_le_add_left (hf _ le_rfl) _)

theorem log_add_three_le_fourth_root_36 {y : ℝ} (hy : 68719476736 ≤ y) :
    Real.log y + 3 ≤ Real.sqrt (Real.sqrt y) / 18 := by
  have hy0 : 0 ≤ y := by linarith
  have hs : (262144 : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hr : (512 : ℝ) ≤ Real.sqrt (Real.sqrt y) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hrpos : 0 < Real.sqrt (Real.sqrt y) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt y) / 512 by positivity)
  have h512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 9
    norm_num at h
    exact h
  rw [Real.log_div hrpos.ne' (by norm_num), Real.log_sqrt (Real.sqrt_nonneg y),
    Real.log_sqrt hy0, h512] at hlog
  have ht := log_two_upper
  linarith

theorem shifted_analytic_origin_error_absorbed {y : ℝ} (hy : 68719476736 ≤ y) :
    2*y/(Real.log y+2317/1000)+shiftedAnalyticLevel y < 2*y/(Real.log y+463/200) := by
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hD0 : 0 < Real.log y + 463/200 := by linarith
  have hD1 : 0 < Real.log y + 2317/1000 := by linarith
  have hprod0 := mul_pos hD0 hD1
  have hr := log_add_three_le_fourth_root_36 hy
  have hprod : (Real.log y+463/200)*(Real.log y+2317/1000) ≤ Real.sqrt y/324 := by
    have hs := Real.sq_sqrt (Real.sqrt_nonneg y)
    have hr0 := Real.sqrt_nonneg (Real.sqrt y)
    have hp : (Real.log y+463/200)*(Real.log y+2317/1000) ≤ (Real.log y+3)^2 := by nlinarith
    have hsq : (Real.log y+3)^2 ≤ Real.sqrt y/324 := by nlinarith
    exact hp.trans hsq
  have hW := shiftedAnalyticLevel_le_sqrt hy0
  have hs := Real.sq_sqrt hy0
  have he : shiftedAnalyticLevel y*((Real.log y+463/200)*(Real.log y+2317/1000)) ≤ y/324 := by
    have h := mul_le_mul hW hprod hprod0.le (Real.sqrt_nonneg y)
    nlinarith
  have hsmall : shiftedAnalyticLevel y < (y/250)/((Real.log y+463/200)*(Real.log y+2317/1000)) := by
    apply (lt_div_iff₀ hprod0).mpr
    linarith
  have hid : 2*y/(Real.log y+463/200)-2*y/(Real.log y+2317/1000) =
      (y/250)/((Real.log y+463/200)*(Real.log y+2317/1000)) := by field_simp; ring
  linarith

/-- The +2.315 analytic tail has no restriction on the interval origin. -/
theorem primeCounting_2315_analytic_tail {x y : ℝ} (hy : 103593750000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+463/200) := by
  by_cases hu : y ≤ 59670000000000
  · exact (primeCounting_shifted_analytic_with_error hy hu).trans_lt
      (shifted_analytic_origin_error_absorbed (by linarith))
  · have hp := primeCounting_reduced_analytic_all_origins (x := x) (by linarith : 58320000000000 ≤ y)
    apply hp.trans_le
    apply div_le_div_of_nonneg_left (by linarith) _ (by norm_num)
    have := Real.log_nonneg (show 1 ≤ y by linarith)
    linarith

end BrunTitchmarsh
