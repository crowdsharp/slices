import BrunTitchmarsh.ExtendedBridgeCells
import BrunTitchmarsh.LargePrimeList
import BrunTitchmarsh.LargeRungTotals100000
import BrunTitchmarsh.IntegerSieveConnection
import BrunTitchmarsh.ModerateRangeAssembly
import BrunTitchmarsh.OppermannUpperBounds
import BrunTitchmarsh.SquareCubicUpperBounds
import BrunTitchmarsh.QuotientPowerApplications

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung650_integer_certificate :
    foldedSieveTotals 1000000000000 650 (largeWheelPrimes 650) 1 1 = (2084121943552, 153397137302799) ∧
      Nat.primeCounting 650 = 118 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung650_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 650 ≤ 100000))
      ((largeBasePrimes_sorted 650).imp Nat.ne_of_lt)]
    exact largeRung650_raw_certificate.2

theorem primeCounting_largeRung650 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2084121943552 * y + rungError 2084121943552 153397137302799 118 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 650 ≤ 100000))
    (largeWheelPrimes_sorted 650) (by norm_num) (by norm_num)
    largeRung650_integer_certificate.1 (le_of_eq largeRung650_integer_certificate.2) hy


theorem largeRung12000_integer_certificate :
    foldedSieveTotals 1000000000000 12000 (largeWheelPrimes 12000) 1 1 = (2751379693374, 2826518457577005) ∧
      Nat.primeCounting 12000 = 1438 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung12000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 12000 ≤ 100000))
      ((largeBasePrimes_sorted 12000).imp Nat.ne_of_lt)]
    exact largeRung12000_raw_certificate.2

theorem primeCounting_largeRung12000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2751379693374 * y + rungError 2751379693374 2826518457577005 1438 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 12000 ≤ 100000))
    (largeWheelPrimes_sorted 12000) (by norm_num) (by norm_num)
    largeRung12000_integer_certificate.1 (le_of_eq largeRung12000_integer_certificate.2) hy


theorem largeRung15000_integer_certificate :
    foldedSieveTotals 1000000000000 15000 (largeWheelPrimes 15000) 1 1 = (2802672531182, 3538268177301032) ∧
      Nat.primeCounting 15000 = 1754 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung15000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 15000 ≤ 100000))
      ((largeBasePrimes_sorted 15000).imp Nat.ne_of_lt)]
    exact largeRung15000_raw_certificate.2

theorem primeCounting_largeRung15000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2802672531182 * y + rungError 2802672531182 3538268177301032 1754 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 15000 ≤ 100000))
    (largeWheelPrimes_sorted 15000) (by norm_num) (by norm_num)
    largeRung15000_integer_certificate.1 (le_of_eq largeRung15000_integer_certificate.2) hy


theorem largeRung18000_integer_certificate :
    foldedSieveTotals 1000000000000 18000 (largeWheelPrimes 18000) 1 1 = (2844194354302, 4242580225665879) ∧
      Nat.primeCounting 18000 = 2064 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung18000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 18000 ≤ 100000))
      ((largeBasePrimes_sorted 18000).imp Nat.ne_of_lt)]
    exact largeRung18000_raw_certificate.2

theorem primeCounting_largeRung18000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2844194354302 * y + rungError 2844194354302 4242580225665879 2064 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 18000 ≤ 100000))
    (largeWheelPrimes_sorted 18000) (by norm_num) (by norm_num)
    largeRung18000_integer_certificate.1 (le_of_eq largeRung18000_integer_certificate.2) hy


theorem largeRung22000_integer_certificate :
    foldedSieveTotals 1000000000000 22000 (largeWheelPrimes 22000) 1 1 = (2890098122785, 5186636097213948) ∧
      Nat.primeCounting 22000 = 2464 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung22000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 22000 ≤ 100000))
      ((largeBasePrimes_sorted 22000).imp Nat.ne_of_lt)]
    exact largeRung22000_raw_certificate.2

theorem primeCounting_largeRung22000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2890098122785 * y + rungError 2890098122785 5186636097213948 2464 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 22000 ≤ 100000))
    (largeWheelPrimes_sorted 22000) (by norm_num) (by norm_num)
    largeRung22000_integer_certificate.1 (le_of_eq largeRung22000_integer_certificate.2) hy


theorem largeRung28000_integer_certificate :
    foldedSieveTotals 1000000000000 28000 (largeWheelPrimes 28000) 1 1 = (2945259364257, 6602330338212901) ∧
      Nat.primeCounting 28000 = 3055 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung28000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 28000 ≤ 100000))
      ((largeBasePrimes_sorted 28000).imp Nat.ne_of_lt)]
    exact largeRung28000_raw_certificate.2

theorem primeCounting_largeRung28000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2945259364257 * y + rungError 2945259364257 6602330338212901 3055 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 28000 ≤ 100000))
    (largeWheelPrimes_sorted 28000) (by norm_num) (by norm_num)
    largeRung28000_integer_certificate.1 (le_of_eq largeRung28000_integer_certificate.2) hy


theorem largeRung35000_integer_certificate :
    foldedSieveTotals 1000000000000 35000 (largeWheelPrimes 35000) 1 1 = (2996259417135, 8252905643366558) ∧
      Nat.primeCounting 35000 = 3732 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung35000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 35000 ≤ 100000))
      ((largeBasePrimes_sorted 35000).imp Nat.ne_of_lt)]
    exact largeRung35000_raw_certificate.2

theorem primeCounting_largeRung35000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2996259417135 * y + rungError 2996259417135 8252905643366558 3732 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 35000 ≤ 100000))
    (largeWheelPrimes_sorted 35000) (by norm_num) (by norm_num)
    largeRung35000_integer_certificate.1 (le_of_eq largeRung35000_integer_certificate.2) hy


theorem largeRung45000_integer_certificate :
    foldedSieveTotals 1000000000000 45000 (largeWheelPrimes 45000) 1 1 = (3053672115607, 10609157122258415) ∧
      Nat.primeCounting 45000 = 4675 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung45000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 45000 ≤ 100000))
      ((largeBasePrimes_sorted 45000).imp Nat.ne_of_lt)]
    exact largeRung45000_raw_certificate.2

theorem primeCounting_largeRung45000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3053672115607 * y + rungError 3053672115607 10609157122258415 4675 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 45000 ≤ 100000))
    (largeWheelPrimes_sorted 45000) (by norm_num) (by norm_num)
    largeRung45000_integer_certificate.1 (le_of_eq largeRung45000_integer_certificate.2) hy


theorem largeRung56000_integer_certificate :
    foldedSieveTotals 1000000000000 56000 (largeWheelPrimes 56000) 1 1 = (3103660817095, 13201810788919756) ∧
      Nat.primeCounting 56000 = 5683 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung56000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 56000 ≤ 100000))
      ((largeBasePrimes_sorted 56000).imp Nat.ne_of_lt)]
    exact largeRung56000_raw_certificate.2

theorem primeCounting_largeRung56000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3103660817095 * y + rungError 3103660817095 13201810788919756 5683 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 56000 ≤ 100000))
    (largeWheelPrimes_sorted 56000) (by norm_num) (by norm_num)
    largeRung56000_integer_certificate.1 (le_of_eq largeRung56000_integer_certificate.2) hy


theorem largeRung70000_integer_certificate :
    foldedSieveTotals 1000000000000 70000 (largeWheelPrimes 70000) 1 1 = (3154585756780, 16495819728163060) ∧
      Nat.primeCounting 70000 = 6935 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung70000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 70000 ≤ 100000))
      ((largeBasePrimes_sorted 70000).imp Nat.ne_of_lt)]
    exact largeRung70000_raw_certificate.2

theorem primeCounting_largeRung70000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3154585756780 * y + rungError 3154585756780 16495819728163060 6935 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 70000 ≤ 100000))
    (largeWheelPrimes_sorted 70000) (by norm_num) (by norm_num)
    largeRung70000_integer_certificate.1 (le_of_eq largeRung70000_integer_certificate.2) hy


theorem largeRung85000_integer_certificate :
    foldedSieveTotals 1000000000000 85000 (largeWheelPrimes 85000) 1 1 = (3198999968057, 20033838800977866) ∧
      Nat.primeCounting 85000 = 8277 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung85000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 85000 ≤ 100000))
      ((largeBasePrimes_sorted 85000).imp Nat.ne_of_lt)]
    exact largeRung85000_raw_certificate.2

theorem primeCounting_largeRung85000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3198999968057 * y + rungError 3198999968057 20033838800977866 8277 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 85000 ≤ 100000))
    (largeWheelPrimes_sorted 85000) (by norm_num) (by norm_num)
    largeRung85000_integer_certificate.1 (le_of_eq largeRung85000_integer_certificate.2) hy


theorem largeRung100000_integer_certificate :
    foldedSieveTotals 1000000000000 100000 (largeWheelPrimes 100000) 1 1 = (3236160029197, 23570127642516725) ∧
      Nat.primeCounting 100000 = 9592 := by
  constructor
  · rw [← integerSieveTotals_eq]
    exact largeRung100000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (largeBasePrimes_covers (by norm_num : 100000 ≤ 100000))
      ((largeBasePrimes_sorted 100000).imp Nat.ne_of_lt)]
    exact largeRung100000_raw_certificate.2

theorem primeCounting_largeRung100000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3236160029197 * y + rungError 3236160029197 23570127642516725 9592 := by
  exact primeCounting_from_folded_certificate (largeWheelPrimes_covers (by norm_num : 100000 ≤ 100000))
    (largeWheelPrimes_sorted 100000) (by norm_num) (by norm_num)
    largeRung100000_integer_certificate.1 (le_of_eq largeRung100000_integer_certificate.2) hy


theorem large_bridge_log_2300000_upper : Real.log (2300000 : ℝ) ≤ (146485/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 2300000) (k := 21) (N := 12)
    (R := 146485/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_2500000_upper : Real.log (2500000 : ℝ) ≤ (147319/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 2500000) (k := 21) (N := 12)
    (R := 147319/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_1170000000_upper : Real.log (1170000000 : ℝ) ≤ (208803/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 1170000000) (k := 30) (N := 12)
    (R := 208803/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_1800000000_upper : Real.log (1800000000 : ℝ) ≤ (213111/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 1800000000) (k := 30) (N := 12)
    (R := 213111/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_2600000000_upper : Real.log (2600000000 : ℝ) ≤ (216788/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 2600000000) (k := 31) (N := 12)
    (R := 216788/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_3900000000_upper : Real.log (3900000000 : ℝ) ≤ (220843/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 3900000000) (k := 31) (N := 12)
    (R := 220843/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_6200000000_upper : Real.log (6200000000 : ℝ) ≤ (225479/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 6200000000) (k := 32) (N := 12)
    (R := 225479/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_10000000000_upper : Real.log (10000000000 : ℝ) ≤ (230259/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 10000000000) (k := 33) (N := 12)
    (R := 230259/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_15500000000_upper : Real.log (15500000000 : ℝ) ≤ (234642/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 15500000000) (k := 33) (N := 12)
    (R := 234642/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_24000000000_upper : Real.log (24000000000 : ℝ) ≤ (239014/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 24000000000) (k := 34) (N := 12)
    (R := 239014/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_38000000000_upper : Real.log (38000000000 : ℝ) ≤ (243609/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 38000000000) (k := 35) (N := 12)
    (R := 243609/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_55000000000_upper : Real.log (55000000000 : ℝ) ≤ (247306/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 55000000000) (k := 35) (N := 12)
    (R := 247306/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem large_bridge_log_80000000000_upper : Real.log (80000000000 : ℝ) ≤ (251053/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 80000000000) (k := 36) (N := 12)
    (R := 251053/10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_large_cell_26000_35000 {x y : ℝ} (hyl : 26000 ≤ y) (hyu : y ≤ 35000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 26000) (u := 35000)
    (a := rungSlope 1582507815766) (b := rungError 1582507815766 17165015631552 19)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_26000_upper bridge_log_35000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung70 (by linarith)

theorem primeCounting_large_cell_35000_65000 {x y : ℝ} (hyl : 35000 ≤ y) (hyu : y ≤ 65000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 35000) (u := 65000)
    (a := rungSlope 1635698053710) (b := rungError 1635698053710 21271396107447 23)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_35000_upper bridge_log_65000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung85 (by linarith)

theorem primeCounting_large_cell_65000_125000 {x y : ℝ} (hyl : 65000 ≤ y) (hyu : y ≤ 125000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 65000) (u := 125000)
    (a := rungSlope 1704904071258) (b := rungError 1704904071258 28409808142553 30)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_65000_upper bridge_log_125000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung120 (by linarith)

theorem primeCounting_large_cell_125000_240000 {x y : ℝ} (hyl : 125000 ≤ y) (hyu : y ≤ 240000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 125000) (u := 240000)
    (a := rungSlope 1781310107417) (b := rungError 1781310107417 39945953548220 40)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_125000_upper bridge_log_240000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung175 (by linarith)

theorem primeCounting_large_cell_240000_380000 {x y : ℝ} (hyl : 240000 ≤ y) (hyu : y ≤ 380000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 240000) (u := 380000)
    (a := rungSlope 1829675137909) (b := rungError 1829675137909 49702405831439 47)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_240000_upper bridge_log_380000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung220 (by linarith)

theorem primeCounting_large_cell_380000_700000 {x y : ℝ} (hyl : 380000 ≤ y) (hyu : y ≤ 700000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 380000) (u := 700000)
    (a := rungSlope 1907163839224) (b := rungError 1907163839224 70011655119617 62)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_380000_upper bridge_log_700000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung300 (by linarith)

theorem primeCounting_large_cell_700000_1250000 {x y : ℝ} (hyl : 700000 ≤ y) (hyu : y ≤ 1250000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 700000) (u := 1250000)
    (a := rungSlope 1969412111987) (b := rungError 1969412111987 92396750510767 78)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_700000_upper bridge_log_1250000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung400 (by linarith)

theorem primeCounting_large_cell_1250000_2300000 {x y : ℝ} (hyl : 1250000 ≤ y) (hyu : y ≤ 2300000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1250000) (u := 2300000)
    (a := rungSlope 2042762282087) (b := rungError 2042762282087 127850139973085 101)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_1250000_upper large_bridge_log_2300000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung550 (by linarith)

theorem primeCounting_large_cell_2300000_2500000 {x y : ℝ} (hyl : 2300000 ≤ y) (hyu : y ≤ 2500000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 2300000) (u := 2500000)
    (a := rungSlope 2084121943552) (b := rungError 2084121943552 153397137302799 118)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_2300000_upper large_bridge_log_2500000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung650 (by linarith)

theorem primeCounting_large_cell_2500000_4400000 {x y : ℝ} (hyl : 2500000 ≤ y) (hyu : y ≤ 4400000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 2500000) (u := 4400000)
    (a := rungSlope 2116770257566) (b := rungError 2116770257566 176990431064895 132)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_2500000_upper bridge_log_4400000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung750 (by linarith)

theorem primeCounting_large_cell_4400000_7500000 {x y : ℝ} (hyl : 4400000 ≤ y) (hyu : y ≤ 7500000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 4400000) (u := 7500000)
    (a := rungSlope 2182371653936) (b := rungError 2182371653936 235656997370164 168)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_4400000_upper bridge_log_7500000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1000 (by linarith)

theorem primeCounting_large_cell_7500000_10000000 {x y : ℝ} (hyl : 7500000 ≤ y) (hyu : y ≤ 10000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 7500000) (u := 10000000)
    (a := rungSlope 2225818784838) (b := rungError 2225818784838 284867710861700 196)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_7500000_upper bridge_log_10000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1200 (by linarith)

theorem primeCounting_large_cell_10000000_14500000 {x y : ℝ} (hyl : 10000000 ≤ y) (hyu : y ≤ 14500000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 10000000) (u := 14500000)
    (a := rungSlope 2260901289535) (b := rungError 2260901289535 331743970514421 222)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_10000000_upper bridge_log_14500000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1400 (by linarith)

theorem primeCounting_large_cell_14500000_21000000 {x y : ℝ} (hyl : 14500000 ≤ y) (hyu : y ≤ 21000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 14500000) (u := 21000000)
    (a := rungSlope 2305455458196) (b := rungError 2305455458196 402355372306156 266)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_14500000_upper bridge_log_21000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1700 (by linarith)

theorem primeCounting_large_cell_21000000_33200000 {x y : ℝ} (hyl : 21000000 ≤ y) (hyu : y ≤ 33200000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 21000000) (u := 33200000)
    (a := rungSlope 2342924201691) (b := rungError 2342924201691 473884390432543 303)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_21000000_upper bridge_log_33200000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung2000 (by linarith)

theorem primeCounting_large_cell_33200000_58000000 {x y : ℝ} (hyl : 33200000 ≤ y) (hyu : y ≤ 58000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 33200000) (u := 58000000)
    (a := rungSlope 2419463010432) (b := rungError 2419463010432 661791223332841 407)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_33200000_upper bridge_log_58000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung2800 (by linarith)

theorem primeCounting_large_cell_58000000_90000000 {x y : ℝ} (hyl : 58000000 ≤ y) (hyu : y ≤ 90000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 58000000) (u := 90000000)
    (a := rungSlope 2470408130091) (b := rungError 2470408130091 826672023923565 489)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_58000000_upper bridge_log_90000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung3500 (by linarith)

theorem primeCounting_large_cell_90000000_133000000 {x y : ℝ} (hyl : 90000000 ≤ y) (hyu : y ≤ 133000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 90000000) (u := 133000000)
    (a := rungSlope 2499793850155) (b := rungError 2499793850155 939586861665669 550)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_90000000_upper bridge_log_133000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung4000 (by linarith)

theorem primeCounting_large_cell_133000000_230000000 {x y : ℝ} (hyl : 133000000 ≤ y) (hyu : y ≤ 230000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 133000000) (u := 230000000)
    (a := rungSlope 2577152985886) (b := rungError 2577152985886 1318105899265503 738)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_133000000_upper bridge_log_230000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung5600 (by linarith)

theorem primeCounting_large_cell_230000000_350000000 {x y : ℝ} (hyl : 230000000 ≤ y) (hyu : y ≤ 350000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 230000000) (u := 350000000)
    (a := rungSlope 2627957317897) (b := rungError 2627957317897 1646400579542740 900)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_230000000_upper bridge_log_350000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung7000 (by linarith)

theorem primeCounting_large_cell_350000000_480000000 {x y : ℝ} (hyl : 350000000 ≤ y) (hyu : y ≤ 480000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 350000000) (u := 480000000)
    (a := rungSlope 2658838281527) (b := rungError 2658838281527 1885157119280621 1007)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_350000000_upper bridge_log_480000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung8000 (by linarith)

theorem primeCounting_large_cell_480000000_800000000 {x y : ℝ} (hyl : 480000000 ≤ y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 480000000) (u := 800000000)
    (a := rungSlope 2709906710174) (b := rungError 2709906710174 2357101994976715 1229)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_480000000_upper bridge_log_800000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung10000 (by linarith)

theorem primeCounting_large_cell_800000000_1170000000 {x y : ℝ} (hyl : 800000000 ≤ y) (hyu : y ≤ 1170000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 800000000) (u := 1170000000)
    (a := rungSlope 2751379693374) (b := rungError 2751379693374 2826518457577005 1438)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_800000000_upper large_bridge_log_1170000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung12000 (by linarith)

theorem primeCounting_large_cell_1170000000_1800000000 {x y : ℝ} (hyl : 1170000000 ≤ y) (hyu : y ≤ 1800000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1170000000) (u := 1800000000)
    (a := rungSlope 2802672531182) (b := rungError 2802672531182 3538268177301032 1754)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_1170000000_upper large_bridge_log_1800000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung15000 (by linarith)

theorem primeCounting_large_cell_1800000000_2600000000 {x y : ℝ} (hyl : 1800000000 ≤ y) (hyu : y ≤ 2600000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1800000000) (u := 2600000000)
    (a := rungSlope 2844194354302) (b := rungError 2844194354302 4242580225665879 2064)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_1800000000_upper large_bridge_log_2600000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung18000 (by linarith)

theorem primeCounting_large_cell_2600000000_3900000000 {x y : ℝ} (hyl : 2600000000 ≤ y) (hyu : y ≤ 3900000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 2600000000) (u := 3900000000)
    (a := rungSlope 2890098122785) (b := rungError 2890098122785 5186636097213948 2464)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_2600000000_upper large_bridge_log_3900000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung22000 (by linarith)

theorem primeCounting_large_cell_3900000000_6200000000 {x y : ℝ} (hyl : 3900000000 ≤ y) (hyu : y ≤ 6200000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 3900000000) (u := 6200000000)
    (a := rungSlope 2945259364257) (b := rungError 2945259364257 6602330338212901 3055)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_3900000000_upper large_bridge_log_6200000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung28000 (by linarith)

theorem primeCounting_large_cell_6200000000_10000000000 {x y : ℝ} (hyl : 6200000000 ≤ y) (hyu : y ≤ 10000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 6200000000) (u := 10000000000)
    (a := rungSlope 2996259417135) (b := rungError 2996259417135 8252905643366558 3732)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_6200000000_upper large_bridge_log_10000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung35000 (by linarith)

theorem primeCounting_large_cell_10000000000_15500000000 {x y : ℝ} (hyl : 10000000000 ≤ y) (hyu : y ≤ 15500000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 10000000000) (u := 15500000000)
    (a := rungSlope 3053672115607) (b := rungError 3053672115607 10609157122258415 4675)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_10000000000_upper large_bridge_log_15500000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung45000 (by linarith)

theorem primeCounting_large_cell_15500000000_24000000000 {x y : ℝ} (hyl : 15500000000 ≤ y) (hyu : y ≤ 24000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 15500000000) (u := 24000000000)
    (a := rungSlope 3103660817095) (b := rungError 3103660817095 13201810788919756 5683)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_15500000000_upper large_bridge_log_24000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung56000 (by linarith)

theorem primeCounting_large_cell_24000000000_38000000000 {x y : ℝ} (hyl : 24000000000 ≤ y) (hyu : y ≤ 38000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 24000000000) (u := 38000000000)
    (a := rungSlope 3154585756780) (b := rungError 3154585756780 16495819728163060 6935)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_24000000000_upper large_bridge_log_38000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung70000 (by linarith)

theorem primeCounting_large_cell_38000000000_55000000000 {x y : ℝ} (hyl : 38000000000 ≤ y) (hyu : y ≤ 55000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 38000000000) (u := 55000000000)
    (a := rungSlope 3198999968057) (b := rungError 3198999968057 20033838800977866 8277)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_38000000000_upper large_bridge_log_55000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung85000 (by linarith)

theorem primeCounting_large_cell_55000000000_80000000000 {x y : ℝ} (hyl : 55000000000 ≤ y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 55000000000) (u := 80000000000)
    (a := rungSlope 3236160029197) (b := rungError 3236160029197 23570127642516725 9592)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_55000000000_upper large_bridge_log_80000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung100000 (by linarith)

theorem primeCounting_large_bridge_80000000000 {x y : ℝ}
    (hyl : 26000 ≤ y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y + 969/400) := by
  by_cases h0 : y ≤ 35000
  · exact primeCounting_large_cell_26000_35000 (by linarith) h0
  by_cases h1 : y ≤ 65000
  · exact primeCounting_large_cell_35000_65000 (by linarith) h1
  by_cases h2 : y ≤ 125000
  · exact primeCounting_large_cell_65000_125000 (by linarith) h2
  by_cases h3 : y ≤ 240000
  · exact primeCounting_large_cell_125000_240000 (by linarith) h3
  by_cases h4 : y ≤ 380000
  · exact primeCounting_large_cell_240000_380000 (by linarith) h4
  by_cases h5 : y ≤ 700000
  · exact primeCounting_large_cell_380000_700000 (by linarith) h5
  by_cases h6 : y ≤ 1250000
  · exact primeCounting_large_cell_700000_1250000 (by linarith) h6
  by_cases h7 : y ≤ 2300000
  · exact primeCounting_large_cell_1250000_2300000 (by linarith) h7
  by_cases h8 : y ≤ 2500000
  · exact primeCounting_large_cell_2300000_2500000 (by linarith) h8
  by_cases h9 : y ≤ 4400000
  · exact primeCounting_large_cell_2500000_4400000 (by linarith) h9
  by_cases h10 : y ≤ 7500000
  · exact primeCounting_large_cell_4400000_7500000 (by linarith) h10
  by_cases h11 : y ≤ 10000000
  · exact primeCounting_large_cell_7500000_10000000 (by linarith) h11
  by_cases h12 : y ≤ 14500000
  · exact primeCounting_large_cell_10000000_14500000 (by linarith) h12
  by_cases h13 : y ≤ 21000000
  · exact primeCounting_large_cell_14500000_21000000 (by linarith) h13
  by_cases h14 : y ≤ 33200000
  · exact primeCounting_large_cell_21000000_33200000 (by linarith) h14
  by_cases h15 : y ≤ 58000000
  · exact primeCounting_large_cell_33200000_58000000 (by linarith) h15
  by_cases h16 : y ≤ 90000000
  · exact primeCounting_large_cell_58000000_90000000 (by linarith) h16
  by_cases h17 : y ≤ 133000000
  · exact primeCounting_large_cell_90000000_133000000 (by linarith) h17
  by_cases h18 : y ≤ 230000000
  · exact primeCounting_large_cell_133000000_230000000 (by linarith) h18
  by_cases h19 : y ≤ 350000000
  · exact primeCounting_large_cell_230000000_350000000 (by linarith) h19
  by_cases h20 : y ≤ 480000000
  · exact primeCounting_large_cell_350000000_480000000 (by linarith) h20
  by_cases h21 : y ≤ 800000000
  · exact primeCounting_large_cell_480000000_800000000 (by linarith) h21
  by_cases h22 : y ≤ 1170000000
  · exact primeCounting_large_cell_800000000_1170000000 (by linarith) h22
  by_cases h23 : y ≤ 1800000000
  · exact primeCounting_large_cell_1170000000_1800000000 (by linarith) h23
  by_cases h24 : y ≤ 2600000000
  · exact primeCounting_large_cell_1800000000_2600000000 (by linarith) h24
  by_cases h25 : y ≤ 3900000000
  · exact primeCounting_large_cell_2600000000_3900000000 (by linarith) h25
  by_cases h26 : y ≤ 6200000000
  · exact primeCounting_large_cell_3900000000_6200000000 (by linarith) h26
  by_cases h27 : y ≤ 10000000000
  · exact primeCounting_large_cell_6200000000_10000000000 (by linarith) h27
  by_cases h28 : y ≤ 15500000000
  · exact primeCounting_large_cell_10000000000_15500000000 (by linarith) h28
  by_cases h29 : y ≤ 24000000000
  · exact primeCounting_large_cell_15500000000_24000000000 (by linarith) h29
  by_cases h30 : y ≤ 38000000000
  · exact primeCounting_large_cell_24000000000_38000000000 (by linarith) h30
  by_cases h31 : y ≤ 55000000000
  · exact primeCounting_large_cell_38000000000_55000000000 (by linarith) h31
  exact primeCounting_large_cell_55000000000_80000000000 (by linarith) hyu

/- Handwritten range assembly and applications, included by generate_large_bridge.py. -/

theorem primeCounting_24225_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  by_cases h : y ≤ 26000
  · exact primeCounting_24225_to_26000 hx hy h
  · exact primeCounting_large_bridge_80000000000 (by linarith) hyu

theorem primeEffectiveShift_24225_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) : (969/400 : ℝ) < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound_large_shift (by linarith) (by norm_num) (by linarith)
    (primeCounting_24225_to_80000000000 hx hy hyu)

theorem primeCounting_sub_24225_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+969/400) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_24225_to_80000000000 hx hy hyu

theorem primeInterval_card_24225_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+969/400) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_24225_to_80000000000 hx hy hyu

theorem primeCounting_242_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+121/50) := by
  apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (121/50 : ℝ) ≤ 969/400)
    (primeCounting_24225_to_80000000000 hx hy hyu)
  have hl := Real.log_nonneg (by linarith : 1 ≤ y)
  linarith

theorem primeCounting_2315_50_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (463 / 200 : ℝ) ≤ 121 / 50)
    (primeCounting_242_to_80000000000 hx hy hyu)
  have hl := Real.log_nonneg (by linarith : 1 ≤ y)
  linarith

theorem primeCounting_shifted_2315_to_80000000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_shifted_2315_small hx hy h50
  exact primeCounting_2315_50_to_80000000000 (by linarith) (by linarith) hyu

theorem primeCounting_shifted13_2315_to_80000000000 {x y : ℝ} (hx : 13 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 80000000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) :=
  primeCounting_shifted_2315_to_80000000000 (by linarith) hy hyu

theorem primeCounting_shifted_2315_large_verified_ranges {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hRange : y ≤ 80000000000 ∨ 162000000000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  rcases hRange with hfinite | hanalytic
  · exact primeCounting_shifted_2315_to_80000000000 hx hy hfinite
  · apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (463 / 200 : ℝ) ≤ 121 / 50)
      (primeCounting_analytic_all_origins hanalytic)
    have hl := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith

theorem primeCounting_242_large_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hRange : y ≤ 80000000000 ∨ 162000000000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  rcases hRange with hfinite | hanalytic
  · exact primeCounting_242_to_80000000000 hx hy hfinite
  · exact primeCounting_analytic_all_origins hanalytic

theorem primeCounting_sub_242_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 121 / 50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_242_to_80000000000 hx hy hyu

theorem primeInterval_card_242_to_80000000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 80000000000) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 121 / 50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_242_to_80000000000 hx hy hyu

theorem primeCounting_sub_shifted_2315_to_80000000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 80000000000) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 463 / 200) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using
    primeCounting_shifted_2315_to_80000000000 hx hy hyu

theorem primeInterval_card_shifted_2315_to_80000000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 80000000000) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 463 / 200) := by
  rw [primeInterval_card_eq_primeCounting_sub (by linarith) (by linarith)]
  exact primeCounting_shifted_2315_to_80000000000 hx hy hyu

theorem oppermann_2315_verified_ranges_large {n : ℕ} (hn : 13 ≤ n)
    (hr : (n : ℝ) ≤ 80000000000 ∨ 162000000000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+463/200) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+463/200) := by
  have hnR : (13 : ℝ) ≤ n := by exact_mod_cast hn
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_shifted_2315_large_verified_ranges (by nlinarith) (by linarith) hr

theorem oppermann_242_verified_ranges_large {n : ℕ} (hn : 51 ≤ n)
    (hr : (n : ℝ) ≤ 80000000000 ∨ 162000000000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+121/50) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+121/50) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_242_large_verified_ranges (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) hr

theorem oppermann_24225_to_80000000000 {n : ℕ} (hn : 51 ≤ n) (hu : n ≤ 80000000000) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+969/400) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+969/400) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_24225_to_80000000000 (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) (by exact_mod_cast hu)

theorem square_interval_242_verified_ranges_large {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 80000000000 ∨ 162000000000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_large_verified_ranges (x := (n : ℝ)^2) (sq_nonneg _) (by linarith) hr
  convert h using 1
  ring

theorem square_interval_decimal_chain_large {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 80000000000 ∨ 162000000000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) ∧
      4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) < 4*(n : ℝ)/(Real.log n+31131/10000) :=
  ⟨square_interval_242_verified_ranges_large hn hr,
    square_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega))⟩

theorem square_interval_24225_large {n : ℕ} (hn : 26 ≤ n) (hu : n ≤ 40000000000) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+969/400) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have huR : (n : ℝ) ≤ 40000000000 := by exact_mod_cast hu
  have h := primeCounting_24225_to_80000000000 (x := (n : ℝ)^2) (y := 2*(n : ℝ))
    (sq_nonneg _) (by linarith) (by linarith)
  convert h using 1
  ring

theorem cubic_interval_242_verified_ranges_large {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 80000000000 ∨ 162000000000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+121/50) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_large_verified_ranges (x := (n : ℝ)^3) (by positivity) (by nlinarith) hr
  convert h using 1
  ring

theorem cubic_interval_decimal_bound_large {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 80000000000 ∨ 162000000000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) < 6*(n : ℝ)*(n+1)/(2*Real.log n+17593/5000) :=
  (cubic_interval_242_verified_ranges_large hn hr).trans
    (cubic_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega)))

theorem cubic_interval_24225_large {n : ℕ} (hn : 4 ≤ n) (hu : 3*(n : ℝ)*(n+1) ≤ 80000000000) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+969/400) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_to_80000000000 (x := (n : ℝ)^3) (by positivity) (by nlinarith) hu
  convert h using 1
  ring

theorem primeCounting_real_power_242_large {x θ : ℝ} (hx : 0 < x) (hy : 50 < x^θ)
    (hr : x^θ ≤ 80000000000 ∨ 162000000000000 ≤ x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+121/50) := by
  simpa only [Real.log_rpow hx] using primeCounting_242_large_verified_ranges hx.le hy hr

theorem quotient_sifting_242_large {x h p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : 50 < h/p)
    (hr : h/p ≤ 80000000000 ∨ 162000000000000 ≤ h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+121/50) := by
  convert primeCounting_242_large_verified_ranges (div_nonneg hx hp.le) hy hr using 1
  ring

theorem primeTriangularSum_242_verified_ranges_large {x h : ℝ} (hx : 0 ≤ x) (hh : 50 < h)
    (hr : h ≤ 80000000000 ∨ 162000000000000 ≤ h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+121/50) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_large_verified_ranges hx hh hr)

theorem primeHarmonicSum_242_verified_ranges_large {x h : ℝ} (hx : 0 < x) (hh : 50 < h)
    (hr : h ≤ 80000000000 ∨ 162000000000000 ≤ h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+121/50)) :=
  primeHarmonicSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_large_verified_ranges hx.le hh hr)

end BrunTitchmarsh
