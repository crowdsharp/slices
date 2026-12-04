import TwinJacobsthal.QLinearNumericalCertificates

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem eulerMascheroniConstant_upper_pass32 :
    Real.eulerMascheroniConstant≤(577705/1000000 : ℝ) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  have hH : (harmonic 1024 : ℝ)≤(7509176/1000000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr harmonic_1024_upper_certificate
  have hlog : Real.log (1024:ℝ)=10*Real.log 2 := by
    rw [show (1024:ℝ)=2^10 by norm_num, Real.log_pow]
    norm_num
  norm_num only [Real.eulerMascheroniSeq', show (1024:ℕ)≠0 by decide, if_false] at h
  rw [hlog] at h
  linarith [Real.log_two_gt_d9]

theorem log_three_upper_pass32 : Real.log 3≤(1098618/1000000 : ℝ) := by
  have h := log_le_rationalLogUpper (n:=3) (k:=2) (by decide) (by decide)
  have hc : (rationalLogUpper 3 2 : ℝ)≤(1098618/1000000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr log_three_upper_certificate
  exact h.trans hc

theorem sixWheelEulerConstant_upper_pass32 :
    sixWheelEulerConstant≤(606721/1000000 : ℝ) := by
  unfold sixWheelEulerConstant
  linarith [eulerMascheroniConstant_upper_pass32, Real.log_two_lt_d9,
    log_three_upper_pass32]

theorem qPrimeLogPartial_256_upper : qPrimeLogPartial 256≤(158657/1000000 : ℝ) := by
  have hc : ((∑ n ∈ Finset.range 256, qPrimeLogRationalUpper n : ℚ) : ℝ)≤
      (158657/1000000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr qPrimeLogRationalUpper_256_certificate
  exact (qPrimeLogPartial_le_rationalUpper 256).trans hc

theorem qPrimeLogTail_256_upper : qPrimeLogTail 256≤(302/1000000 : ℝ) := by
  have hlog : Real.log (256:ℝ)=8*Real.log 2 := by
    rw [show (256:ℝ)=2^8 by norm_num, Real.log_pow]
    norm_num
  unfold qPrimeLogTail
  rw [hlog]
  norm_num
  linarith [Real.log_two_lt_d9]

/-- A numerical bound on the whole convergent prime sum, including its infinite tail. -/
theorem qPrimeLogSum_upper : qPrimeLogSum≤(158959/1000000 : ℝ) := by
  have h := (qPrimeLogSum_partial_bounds (N:=256) (by decide)).2
  norm_num only [Nat.cast_ofNat] at h
  linarith [qPrimeLogPartial_256_upper, qPrimeLogTail_256_upper]

/-- A strengthened numerical upper bound on the actual linear contour coefficient. -/
theorem qContourLinearCoefficient_upper :
    qContourLinearCoefficient≤(422300/1000000 : ℝ) := by
  rw [qContourLinearCoefficient_prime_sum]
  calc
    _ ≤ qContourLeadingCoefficient*(6*(606721/1000000)-1+158959/1000000) := by
      apply mul_le_mul_of_nonneg_left _ qContourLeadingCoefficient_positive.le
      linarith [sixWheelEulerConstant_upper_pass32, qPrimeLogSum_upper]
    _ ≤ (15085973/100000000)*(6*(606721/1000000)-1+158959/1000000) :=
      mul_le_mul_of_nonneg_right qContourLeadingCoefficient_enclosure.2 (by norm_num)
    _ ≤ _ := by norm_num

/-- The B_Q coefficient bound in the revised manuscript, now without hypotheses. -/
theorem qContourLinearCoefficient_paper_upper :
    qContourLinearCoefficient≤(422460/1000000 : ℝ) :=
  qContourLinearCoefficient_upper.trans (by norm_num)

end
end TwinJacobsthal
