import Pass76Main
import Pass75Moment

namespace TwinBrunSieve.Certificate76
open MeasureTheory
set_option maxHeartbeats 3000000

noncomputable def weightedErrorDensity (θ v : ℝ) : ℝ :=
  v^(-(2/5 : ℝ))*|linearWeightSlope θ v|
noncomputable def weightedErrorMoment (θ : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, weightedErrorDensity θ v

theorem weightedErrorDensity_nonneg (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ weightedErrorDensity θ v :=
  mul_nonneg (Real.rpow_nonneg hv _) (abs_nonneg _)

theorem weightedErrorDensity_integrable {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    IntervalIntegrable (weightedErrorDensity θ) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ)< -(2/5))).mul_continuousOn
  apply (linearWeightSlope_continuousOn hθ hθ2).abs.mono
  intro v hv
  simpa using hv.1

theorem weightedErrorMoment_subinterval {θ a : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ v in a..1, weightedErrorDensity θ v) ≤ weightedErrorMoment θ := by
  apply intervalIntegral.integral_mono_interval ha ha1 (le_refl 1) _
    (weightedErrorDensity_integrable hθ hθ2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact weightedErrorDensity_nonneg θ hv.1.le

theorem actualSieveError_scaled_integrable {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    IntervalIntegrable (fun v : ℝ => actualSieveError (Q*v)*linearWeightSlope θ v)
      volume (1/Q) 1 := by
  have hQ0 : 0 < Q := by linarith
  have h := ((actualSieveError_scaledSlope_integrable hθ hθ2 hQ).comp_mul_left Q).const_mul Q
  rw [div_self hQ0.ne'] at h
  convert h using 1
  funext v
  rw [show Q*v/Q=v by field_simp]
  field_simp

/-- The manuscript's integral remainder, with the stronger established J constant. -/
theorem weightedFiveRoughJ_sharp_error_bound {θ Q M : ℝ} (hM0 : 0 ≤ M)
    (hR : ∀ u : ℝ, 0 < u → |actualSieveError u| ≤ M*u^(-(2/5:ℝ)))
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    |weightedFiveRoughJ θ Q-weightedSieveMain θ Q| ≤
      M*Q^(-(2/5 : ℝ))*(linearWeight θ 1+weightedErrorMoment θ) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < 1/Q := one_div_pos.mpr hQ0
  have hq1 : 1/Q ≤ 1 := (div_le_iff₀ hQ0).mpr (by linarith)
  have hi := actualSieveError_scaled_integrable hθ hθ2 hQ
  have hd := (weightedErrorDensity_integrable hθ hθ2).mono_set
    (show Set.uIcc (1/Q) 1 ⊆ Set.uIcc (0 : ℝ) 1 by
      rw [Set.uIcc_of_le hq1,Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro v hv; exact ⟨hq0.le.trans hv.1,hv.2⟩)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hq1 hi.norm
    (hd.const_mul (M*Q^(-(2/5 : ℝ)))) (by
      intro v hv
      have hv0 : 0 < v := hq0.trans hv.1
      have he := mul_le_mul_of_nonneg_right
        (hR _ (mul_pos hQ0 hv0)) (abs_nonneg (linearWeightSlope θ v))
      change |actualSieveError (Q*v)| *|linearWeightSlope θ v| ≤ _ at he
      rw [Real.mul_rpow hQ0.le hv0.le] at he
      simpa only [Real.norm_eq_abs,abs_mul,weightedErrorDensity,mul_assoc] using he)
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun v : ℝ => actualSieveError (Q*v)*linearWeightSlope θ v) hq1
  rw [Real.norm_eq_abs] at hn
  have hI := hn.trans hm
  rw [intervalIntegral.integral_const_mul] at hI
  have hM := mul_le_mul_of_nonneg_left (weightedErrorMoment_subinterval hθ hθ2 hq0.le hq1)
    (show 0 ≤ M*Q^(-(2/5 : ℝ)) by positivity)
  have heq : (∫ u in (1 : ℝ)..Q, actualSieveError u*linearWeightSlope θ (u/Q)/Q) =
      ∫ v in (1/Q)..1, actualSieveError (Q*v)*linearWeightSlope θ v := by
    rw [integral_scaled_unit hQ0]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [show Q*v/Q=v by field_simp]
  rw [weightedFiveRoughJ_error_identity hθ hθ2 hQ,heq]
  have h := abs_sub (actualSieveError Q*linearWeight θ 1)
    (∫ v in (1/Q)..1, actualSieveError (Q*v)*linearWeightSlope θ v)
  have hw := (linearWeight_bounds hθ hθ2 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).1
  rw [abs_mul,abs_of_pos hw] at h
  have hE := mul_le_mul_of_nonneg_right (hR _ hQ0) hw.le
  change |actualSieveError Q| *linearWeight θ 1 ≤ _ at hE
  nlinarith
end TwinBrunSieve.Certificate76
