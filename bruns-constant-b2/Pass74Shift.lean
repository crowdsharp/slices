import Pass74Denominator
import Pass73A6

namespace TwinBrunSieve.Certificate74
/-! Numerical comparison for the v31 denominator on its full stated range. -/
private theorem log_start_five_eleven_lower : (269/10 : ℝ) ≤ Real.log 500000000000 := by
  have h := rational_log_certificate (x:=500000000000) (q:=500000000000/(2^39))
    (lo:=269/10) (hi:=27) 39 12
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h.1

private theorem log_ge_269_tenths {y : ℝ} (hy : 500000000000 ≤ y) :
    (269/10 : ℝ) ≤ Real.log y :=
  log_start_five_eleven_lower.trans (Real.log_le_log (by norm_num) hy)

private theorem negative_fifth_power_start_upper {y : ℝ} (hy : 500000000000 ≤ y) :
    y^(-(1/5 : ℝ)) ≤ (5/1093 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hr : (1093/5 : ℝ) ≤ y^(1/5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hy0.le _)
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
    nlinarith
  rw [Real.rpow_neg hy0.le]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1093/5) hr
  norm_num only [one_div] at h
  convert h using 1 <;> norm_num

private theorem negative_half_power_start_upper {y : ℝ} (hy : 500000000000 ≤ y) :
    y^(-(1/2 : ℝ)) ≤ (1/700000 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hr : (700000 : ℝ) ≤ y^(1/2 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Real.rpow_nonneg hy0.le _)
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
    linarith
  rw [Real.rpow_neg hy0.le]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<700000) hr

noncomputable def printedShift (y : ℝ) : ℝ :=
  975373/100000 - (530377/100000 + (4920007/100)*y^(-(1/5 : ℝ)) +
    (9161/100)*y^(-(1/2 : ℝ)))/Real.log y

theorem printed_shift_lower {y : ℝ} (hy : 500000000000 ≤ y) :
    (11896:ℝ)/10000 < printedShift y := by
  have hl := log_ge_269_tenths hy
  have hlog : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hl
  unfold printedShift
  have h : (530377/100000 + (4920007/100)*y^(-(1/5 : ℝ)) +
      (9161/100)*y^(-(1/2 : ℝ)))/Real.log y < 975373/100000 - 11896/10000 := by
    apply (div_lt_iff₀ hlog).2
    linarith only [negative_fifth_power_start_upper hy,negative_half_power_start_upper hy,hl]
  linarith only [h]

/-- The sole coefficient hypothesis here is an upper bound for the term of order y^(-1/5).
This compares the two polynomials after the analytic Abel step. -/
theorem printed_denominator_le_expansion {y e : ℝ} (hy : 500000000000 ≤ y)
    (he : e ≤ 4920007/100) :
    Real.log y*(Real.log y+printedShift y) ≤
    (Real.log y)^2+(2*abelLinear-2*Real.log siftingScale)*Real.log y +
    ((Real.log siftingScale)^2-2*abelLinear*Real.log siftingScale+4*abelConstant) -
    e*y^(-(1/5 : ℝ)) -
    ((4/(kernelMoment 0/2))*((2*(kernelMoment 0/2)+Certificate72.constantCoefficient)/(111/100))*
      Real.sqrt siftingScale)*y^(-(1/2 : ℝ)) := by
  have hy0 : (0:ℝ) ≤ y := by linarith
  have hl := log_ge_269_tenths hy
  have hlog : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hl
  have ha : (975373:ℝ)/10^5 ≤ 2*abelLinear-2*Real.log siftingScale :=
    Certificate73.linear_denominator_coefficient_lower
  have h6 := mul_le_mul_of_nonneg_right ha hlog.le
  have h8 := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hy0 (-(1/5:ℝ)))
  have h9 := mul_le_mul_of_nonneg_right a9_v31 (Real.rpow_nonneg hy0 (-(1/2:ℝ)))
  unfold printedShift
  have cancel (t : ℝ) : Real.log y * (t/Real.log y) = t := by
    rw [mul_comm, div_mul_cancel₀ _ hlog.ne']
  rw [mul_add, mul_sub, cancel]
  linarith only [h6,a7_v31,h8,h9,sq (Real.log y)]

theorem printed_denominator_positive {y : ℝ} (hy : 500000000000 ≤ y) :
    0 < Real.log y*(Real.log y+printedShift y) := by
  have hl := log_ge_269_tenths hy
  have hs := printed_shift_lower hy
  exact mul_pos (by linarith) (by linarith)
end TwinBrunSieve.Certificate74
