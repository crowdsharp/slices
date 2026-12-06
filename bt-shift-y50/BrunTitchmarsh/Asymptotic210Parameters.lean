import Mathlib.Analysis.Real.Pi.Bounds
import BrunTitchmarsh.Eta210Certified

/-! Numerical bounds for the manuscript's wheel-210 asymptotic parameter.
These evaluate the parameter; the limiting prime-counting theorem is separate. -/
namespace BrunTitchmarsh

noncomputable def selbergB210 : ℝ :=
  (106 / 35 : ℝ) * (upsilonDensity 210 / (8 / 35 : ℝ)) ^ 2

noncomputable def selbergAsymptoticShift210 : ℝ :=
  2 * selbergEta 210 - Real.log (2 * selbergB210) - 1

theorem upsilonDensity_210_ratio_bounds :
    0 < upsilonDensity 210 / (8 / 35 : ℝ) ∧
      upsilonDensity 210 / (8 / 35 : ℝ) ≤ (1289 / 1250 : ℝ) := by
  rw [upsilonDensity_210]
  have hp := Real.pi_pos
  have hlo := Real.pi_gt_d4
  have heq : (756 / (325 * Real.pi ^ 2)) / (8 / 35 : ℝ) =
      1323 / (130 * Real.pi ^ 2) := by ring
  rw [heq]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 130 * Real.pi ^ 2)).mpr
    nlinarith

theorem selbergB210_bounds : 0 < selbergB210 ∧ selbergB210 ≤ (3221 / 1000 : ℝ) := by
  have h := upsilonDensity_210_ratio_bounds
  unfold selbergB210
  constructor
  · exact mul_pos (by norm_num) (sq_pos_of_pos h.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ (1289 / 1250 : ℝ) + upsilonDensity 210 / (8 / 35 : ℝ) by linarith)]

theorem log_6442_upper : Real.log (3221 / 500 : ℝ) ≤ (1863 / 1000 : ℝ) := by
  have hs := (logSeries_bounds (q := 1221 / 5221) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have heq : Real.log (3221 / 500 : ℝ) = 2 * Real.log 2 + Real.log (3221 / 2000 : ℝ) := by
    have h4 := Real.log_pow (2 : ℝ) 2
    norm_num at h4
    rw [← h4, ← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hrat : (2 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (1221 / 5221) 12 + logSeriesError (1221 / 5221) 12 ≤ 1863 / 1000 := by
    norm_num [logSeries, logSeriesError, Finset.sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

theorem selbergAsymptoticShift210_lower : (24263 / 10000 : ℝ) ≤
    selbergAsymptoticShift210 := by
  have hb := selbergB210_bounds
  have hl : Real.log (2 * selbergB210) ≤ (1863 / 1000 : ℝ) :=
    (Real.log_le_log (by linarith : 0 < 2 * selbergB210)
      (by linarith : 2 * selbergB210 ≤ 3221 / 500)).trans log_6442_upper
  have he := selbergEta_210_lower
  unfold selbergAsymptoticShift210
  linarith

end BrunTitchmarsh
