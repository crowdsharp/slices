import BrunTitchmarsh.ModerateRangeAssembly

/-! Rationally certified denominator simplifications in the square and cubic corollaries. -/
namespace BrunTitchmarsh

theorem log_three_gt_10986 : (5493/5000 : ℝ) < Real.log 3 := by
  have h := logNatLower_sound (n := 3) (k := 1) (by norm_num)
  have hv : 1098610000000 ≤ logNatLower 3 1 := by decide
  have hvR : (1098610000000 : ℝ) ≤ logNatLower 3 1 := by exact_mod_cast hv
  linarith

theorem square_denominator_gt {n : ℝ} (hn : 0 < n) :
    Real.log n+31131/10000 < Real.log (2*n)+121/50 := by
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne']
  linarith [log_two_lower]

theorem square_ratio_decimal_bound {n : ℝ} (hn : 1 ≤ n) :
    4*n/(Real.log (2*n)+121/50) < 4*n/(Real.log n+31131/10000) := by
  have hl := Real.log_nonneg hn
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (square_denominator_gt (by linarith))

theorem cubic_denominator_gt {n : ℝ} (hn : 1 ≤ n) :
    2*Real.log n+17593/5000 < Real.log (3*n*(n+1))+121/50 := by
  have hp : 0 < n := by linarith
  have hlog : Real.log (3*n*(n+1)) = Real.log 3+Real.log n+Real.log (n+1) := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) hp.ne') (by linarith : n+1 ≠ 0),
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hp.ne']
  have hmono := Real.log_le_log hp (show n ≤ n+1 by linarith)
  rw [hlog]
  linarith [log_three_gt_10986]

theorem cubic_ratio_decimal_bound {n : ℝ} (hn : 1 ≤ n) :
    6*n*(n+1)/(Real.log (3*n*(n+1))+121/50) <
      6*n*(n+1)/(2*Real.log n+17593/5000) := by
  have hl := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (cubic_denominator_gt hn)

end BrunTitchmarsh
