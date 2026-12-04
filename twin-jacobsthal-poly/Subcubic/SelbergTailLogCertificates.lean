import Subcubic.LogSeriesCertificates

/-! Rational interval certificates for the four logarithms in Lemma 4.5. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic

theorem log_3721_upper : Real.log 3721 ≤ (8221747732114/1000000000000:ℝ) := by
  have h := dyadicLogUpperN_bound (x := 3721) (by norm_num) 11 24 (by norm_num)
  have hc : dyadicLogUpperN 11 24 3721 ≤ (8221747732114/1000000000000:ℚ) := by
    norm_num [dyadicLogUpperN, Finset.sum_range_succ]
  exact h.trans (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc)

theorem log_wheel_three_lower :
    (1088983971440/1000000000000:ℝ) ≤ Real.log (11163/3757) := by
  have h := logSeriesLower_bound (x := 11163/3757) (by norm_num) 20
  have hc : (1088983971440/1000000000000:ℚ) ≤ logSeriesLower 20 (11163/3757) := by
    norm_num [logSeriesLower, Finset.sum_range_succ]
  have hh := (show (1088983971440/1000000000000:ℝ) ≤
    (logSeriesLower 20 (11163/3757):ℝ) by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc).trans h
  norm_num at hh ⊢
  exact hh

theorem log_wheel_five_lower :
    (1531899732659/1000000000000:ℝ) ≤ Real.log (18605/4021) := by
  have h := logSeriesLower_bound (x := 18605/4021) (by norm_num) 20
  have hc : (1531899732659/1000000000000:ℚ) ≤ logSeriesLower 20 (18605/4021) := by
    norm_num [logSeriesLower, Finset.sum_range_succ]
  have hh := (show (1531899732659/1000000000000:ℝ) ≤
    (logSeriesLower 20 (18605/4021):ℝ) by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc).trans h
  norm_num at hh ⊢
  exact hh

theorem log_wheel_seven_lower :
    (1363632974953/1000000000000:ℝ) ≤ Real.log (26047/6661) := by
  have h := logSeriesLower_bound (x := 26047/6661) (by norm_num) 20
  have hc : (1363632974953/1000000000000:ℚ) ≤ logSeriesLower 20 (26047/6661) := by
    norm_num [logSeriesLower, Finset.sum_range_succ]
  have hh := (show (1363632974953/1000000000000:ℝ) ≤
    (logSeriesLower 20 (26047/6661):ℝ) by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc).trans h
  norm_num at hh ⊢
  exact hh

end Subcubic
