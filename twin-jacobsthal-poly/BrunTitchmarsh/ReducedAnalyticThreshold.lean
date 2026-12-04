import BrunTitchmarsh.OriginErrorAbsorption
import BrunTitchmarsh.ImprovedEta210

/-! Sharper inputs for the bounded range 3e6≤W≤1e8. -/
namespace BrunTitchmarsh

theorem sqrt_ge_1732 {W : ℝ} (hW : 3000000 ≤ W) : 1732 ≤ Real.sqrt W := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem normalizedJ_reduced_window {W : ℝ} (hW : 3000000 ≤ W) :
    Real.log W + 263377 / 100000 ≤ normalizedJ W := by
  have h := jSum_210_improved_normalized_lower (X := W) (by linarith)
  have hs := sqrt_ge_1732 hW
  have he : (609 / 32 : ℝ) / Real.sqrt W ≤ (609 / 55424 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt W)).mpr
    linarith
  change Real.log W + 2644763933085 / 1000000000000 - (609 / 32 : ℝ) / Real.sqrt W < normalizedJ W at h
  linarith

theorem normalizedUpsilon_reduced_window {W : ℝ} (hW : 3000000 ≤ W) :
    normalizedUpsilon W ≤ (10343 / 10000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith
  have h := (abs_le.mp (upsilonSum_210_error_certified hW0)).2
  have hs := sqrt_ge_1732 hW
  have hsq := Real.sq_sqrt hW0
  have hroot : 1732 * Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (show 0 ≤ Real.sqrt W - 1732 by linarith)]
  have hr := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW0
  unfold normalizedUpsilon
  norm_num at hr
  nlinarith

theorem reduced_window_denominator_pos {W : ℝ} (hW : 3000000 ≤ W) :
    0 < Real.log W + 263377 / 100000 := by
  have := Real.log_nonneg (show 1 ≤ W by linarith)
  linarith

theorem reduced_window_denominator_cap {W : ℝ} (hW : 3000000 ≤ W)
    (hW' : W ≤ 100000000) : 2 * (Real.log W + 263377 / 100000) + 1 ≤ 44 := by
  have hlog : Real.log W ≤ Real.log ((2 : ℝ)^27) :=
    Real.log_le_log (by linarith) (by norm_num; linarith)
  rw [Real.log_pow] at hlog
  have ht := log_two_upper
  norm_num at hlog
  linarith

theorem primeCounting_reduced_window_envelope {W x y : ℝ} (hW : 3000000 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / (Real.log W + 263377 / 100000) +
      (81 / 25 : ℝ) * W^2 / (Real.log W + 263377 / 100000)^2 := by
  have h := primeCounting_analytic_transfer (by linarith : 7 ≤ W) hx hy
    (reduced_window_denominator_pos hW) (normalizedJ_reduced_window hW)
    (normalizedUpsilon_reduced_window hW)
  apply h.trans
  apply add_le_add_left
  have hn : 0 ≤ W^2 / (Real.log W + 263377 / 100000)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ((106 / 35 : ℝ) * (10343 / 10000)^2) *
        (W^2 / (Real.log W + 263377 / 100000)^2) := by
          rw [div_pow]
          ring
    _ ≤ (81 / 25 : ℝ) * (W^2 / (Real.log W + 263377 / 100000)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

theorem finiteAnalyticLevel_reduced_bounds {y : ℝ} (hy : 58320000000000 ≤ y)
    (hy' : y ≤ 64800000000000000) :
    3000000 ≤ finiteAnalyticLevel y ∧ finiteAnalyticLevel y ≤ 100000000 := by
  unfold finiteAnalyticLevel
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · norm_num; linarith

theorem primeCounting_reduced_window {W x y : ℝ} (hW : 3000000 ≤ W)
    (hW' : W ≤ 100000000) (hx : W ≤ x) (hy : y = (162 / 25 : ℝ) * W^2) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 24213 / 10000) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hD : 0 < Real.log y + 24213 / 10000 := by
    have := Real.log_nonneg hy1
    linarith
  have hlog : Real.log y = Real.log (162 / 25 : ℝ) + 2 * Real.log W := by
    rw [hy, Real.log_mul (by norm_num) (pow_ne_zero _ hw0.ne'), Real.log_pow]
    norm_num
  have hlogc := log_648_upper
  have hLD : (Real.log y + 24213 / 10000) + 1 ≤
      2 * (Real.log W + 263377 / 100000) + 1 / (44 : ℝ) := by linarith
  have hp := primeCounting_reduced_window_envelope hW hx hy0
  have hp' : intervalPrimeCount x y ≤ y / (Real.log W + 263377 / 100000) +
      y / (2 * (Real.log W + 263377 / 100000)^2) := by
    convert hp using 1
    rw [hy]
    rw [div_mul_eq_div_div]
    ring
  exact optimized_denominator_with_cap hy0 (reduced_window_denominator_pos hW) hD
    (reduced_window_denominator_cap hW hW') hLD hp'

theorem primeCounting_reduced_analytic_range {x y : ℝ} (hy : 58320000000000 ≤ y)
    (hy' : y ≤ 64800000000000000) (hx : finiteAnalyticLevel y ≤ x) :
    intervalPrimeCount x y ≤ 2 * y / (Real.log y + 24213 / 10000) :=
  primeCounting_reduced_window (finiteAnalyticLevel_reduced_bounds hy hy').1
    (finiteAnalyticLevel_reduced_bounds hy hy').2 hx (finiteAnalyticLevel_relation (by linarith))

/-- Improved analytic range, including the retained infinite window. -/
theorem primeCounting_reduced_analytic_far_origin {x y : ℝ}
    (hy : 58320000000000 ≤ y) (hx : analyticLevel y ≤ x) :
    intervalPrimeCount x y ≤ 2*y/(Real.log y+24213/10000) := by
  by_cases hu : y ≤ 64800000000000000
  · exact primeCounting_reduced_analytic_range hy hu
      ((finiteAnalyticLevel_le_analyticLevel (by linarith)).trans hx)
  · exact primeCounting_large_far_origin (by linarith) hx

theorem primeCounting_reduced_analytic_with_origin_error {x y : ℝ}
    (hy : 58320000000000 ≤ y) :
    intervalPrimeCount x y ≤ 2*y/(Real.log y+24213/10000)+analyticLevel y := by
  have hW : 0 ≤ analyticLevel y := Real.sqrt_nonneg _
  by_cases hx : analyticLevel y ≤ x
  · exact (primeCounting_reduced_analytic_far_origin hy hx).trans (le_add_of_nonneg_right hW)
  · exact (intervalPrimeCount_le_shifted hW (le_of_not_ge hx) (by linarith)).trans
      (add_le_add_right (primeCounting_reduced_analytic_far_origin hy le_rfl) _)

/-- The threshold is explicit and independent of the interval origin. -/
theorem primeCounting_reduced_analytic_all_origins {x y : ℝ}
    (hy : 58320000000000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+121/50) :=
  (primeCounting_reduced_analytic_with_origin_error hy).trans_lt
    (analytic_origin_error_absorbed (by linarith))

theorem primeCounting_sub_reduced_analytic_all_origins {x y : ℝ}
    (hy : 58320000000000 ≤ y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+121/50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using
    (primeCounting_reduced_analytic_all_origins (x := x) hy)

theorem primeInterval_card_reduced_analytic {x y : ℝ} (hx : 0 ≤ x)
    (hy : 58320000000000 ≤ y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+121/50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_reduced_analytic_all_origins hy

end BrunTitchmarsh
