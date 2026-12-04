import Angular97

namespace TwinBrunSieve.Certificate98
open Certificate76 Certificate90Fourier MeasureTheory
set_option maxHeartbeats 1000000

theorem error_moment_upper : weightedErrorMoment regularTheta ≤ 5 := by
  have hpow : IntervalIntegrable (fun v : ℝ => v^(-(2/5:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1)
    (weightedErrorDensity_integrable (by norm_num : 0<regularTheta) (by norm_num))
    (hpow.mul_const (1/regularTheta)) (by
      intro v hv
      exact mul_le_mul_of_nonneg_left
        (linearWeightSlope_abs_bound (by norm_num : 0<regularTheta) (by norm_num) hv.1.le)
        (Real.rpow_nonneg hv.1.le _))
  change weightedErrorMoment regularTheta ≤ _ at hm
  rw [intervalIntegral.integral_mul_const,integral_rpow] at hm
  · norm_num [regularTheta] at hm ⊢
    linarith only [hm]
  · norm_num

theorem weighted_error_small {Q : ℝ} (hQ : 10^19≤Q) :
    |weightedFiveRoughJ regularTheta Q-weightedSieveMain regularTheta Q| ≤ 1/10000 := by
  have hQ0 : 0<Q := by linarith only [hQ]
  have hpow : 5000^2 ≤ Q^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hQ0.le _)
    rw [← Real.rpow_mul_natCast hQ0.le]
    norm_num
    nlinarith only [sq_nonneg (Q-5000^5),hQ]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5000^2) hpow
  have he := (Certificate90.abel_supremum_bound (by linarith : 1≤Q)
    (by norm_num : 0<regularTheta) (by norm_num)).1.trans (min_le_left _ _)
  have hw := (linearWeight_bounds (by norm_num : 0<regularTheta) (by norm_num)
    (by norm_num : (1:ℝ)∈Set.Icc 0 1)).2
  have hm := error_moment_upper
  have hp : 0≤Q^(-(2/5:ℝ)) := Real.rpow_nonneg hQ0.le _
  have hbound : 350*Q^(-(2/5:ℝ))*(linearWeight regularTheta 1+weightedErrorMoment regularTheta) ≤
      2100*Q^(-(2/5:ℝ)) := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hw hm) (show 0≤350*Q^(-(2/5:ℝ)) by positivity)]
  rw [Real.rpow_neg hQ0.le,← one_div] at he hbound
  exact he.trans (hbound.trans (by linarith only [hi]))

theorem finite_base_lower {Q : ℝ} (hQ : 10^19≤Q) :
    actualSieveA2*((Real.log Q)^2+(5298/1000)*Real.log Q-4) ≤ weightedFiveRoughJ regularTheta Q := by
  have hQ0 : 0<Q := by linarith only [hQ]
  have hQ1 : 1≤Q := by linarith only [hQ]
  have hL := Real.log_nonneg hQ1
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hb : 0≤actualSieveA1 := le_trans (by norm_num) Certificate72.linear_coefficient_enclosure.1
  have hc := Certificate90Curve.manuscript_constant_coefficient
  have hA := Certificate90.manuscript_quadratic_coefficient
  have hB := Certificate74.eta_ratio_v31
  have he : actualSieveA1 = actualSieveA2*Certificate72.etaRatio := by
    change _=actualSieveA2*(actualSieveA1/actualSieveA2); field_simp [ha.ne']
  have hm := polynomialAbelMain_lower (θ:=regularTheta) (by norm_num) (by norm_num) hQ1 ha.le hb
    (by linarith only [hc.1] : 0≤actualSieveA0)
  rw [← weightedSieveMain_eq_polynomialAbelMain hQ1] at hm
  have herr := (abs_le.mp (weighted_error_small hQ)).1
  have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*actualSieveA2 by positivity)
    (linearKernelLogIntegral_nonpos (by norm_num : 0<regularTheta) (by norm_num))
  have htail : (2*actualSieveA2+actualSieveA0)/(regularTheta*Q)≤1/10000 := by
    rw [div_le_iff₀ (mul_pos (by norm_num : 0<regularTheta) hQ0)]
    unfold regularTheta; linarith only [hA.2,hc.2,hQ]
  have hI := finite_kernel_inputs.2
  have hs := mul_le_mul_of_nonneg_left (show 5298/1000≤Certificate72.etaRatio-2*linearKernelIntegral regularTheta by
      linarith only [hB.1,hI]) ha.le
  have hs' : actualSieveA2*(5298/1000)*Real.log Q ≤
      (actualSieveA1-2*actualSieveA2*linearKernelIntegral regularTheta)*Real.log Q := by
    apply mul_le_mul_of_nonneg_right _ hL
    rw [he]; linarith only [hs]
  have hBupper : actualSieveA1≤52/100 := by
    rw [he]
    exact (mul_le_mul hA.2.le hB.2.le (le_trans (by norm_num : (0:ℝ)≤818143851/10^8) hB.1.le) (by norm_num)).trans (by norm_num)
  have hi' := mul_le_mul_of_nonneg_left hI hb
  linarith only [hi',hBupper,hc.1,hA.1,hm,herr,hneg,htail,hs']
end TwinBrunSieve.Certificate98
