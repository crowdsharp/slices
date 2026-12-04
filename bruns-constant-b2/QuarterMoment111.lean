import Pass76Moment
import DonorQuarter110

namespace TwinBrunSieve.Certificate111Quarter
open Certificate76
open MeasureTheory
set_option maxHeartbeats 3000000

noncomputable def quarterErrorDensity (θ v : ℝ) : ℝ :=
  v^(-(1/4 : ℝ))*|linearWeightSlope θ v|
noncomputable def quarterErrorMoment (θ : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, quarterErrorDensity θ v

theorem quarterErrorDensity_nonneg (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ quarterErrorDensity θ v :=
  mul_nonneg (Real.rpow_nonneg hv _) (abs_nonneg _)

theorem quarterErrorDensity_integrable {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    IntervalIntegrable (quarterErrorDensity θ) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ)< -(1/4))).mul_continuousOn
  apply (linearWeightSlope_continuousOn hθ hθ2).abs.mono
  intro v hv
  simpa using hv.1

theorem quarterErrorMoment_nonneg {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    0 ≤ quarterErrorMoment θ :=
  intervalIntegral.integral_nonneg (by norm_num) (fun v hv => quarterErrorDensity_nonneg θ hv.1)

theorem quarterErrorMoment_subinterval {θ a : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ v in a..1, quarterErrorDensity θ v) ≤ quarterErrorMoment θ := by
  apply intervalIntegral.integral_mono_interval ha ha1 (le_refl 1) _
    (quarterErrorDensity_integrable hθ hθ2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact quarterErrorDensity_nonneg θ hv.1.le

/-- The retained Abel proof with the directly integrated quarter-power moment. -/
theorem weightedFiveRoughJ_quarter_error_bound {θ Q M : ℝ} (hM0 : 0 ≤ M)
    (hR : ∀ u : ℝ, 0 < u → |actualSieveError u| ≤ M*u^(-(1/4:ℝ)))
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    |weightedFiveRoughJ θ Q-weightedSieveMain θ Q| ≤
      M*Q^(-(1/4 : ℝ))*(linearWeight θ 1+quarterErrorMoment θ) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < 1/Q := one_div_pos.mpr hQ0
  have hq1 : 1/Q ≤ 1 := (div_le_iff₀ hQ0).mpr (by linarith)
  have hi := actualSieveError_scaled_integrable hθ hθ2 hQ
  have hd := (quarterErrorDensity_integrable hθ hθ2).mono_set
    (show Set.uIcc (1/Q) 1 ⊆ Set.uIcc (0 : ℝ) 1 by
      rw [Set.uIcc_of_le hq1,Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro v hv; exact ⟨hq0.le.trans hv.1,hv.2⟩)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hq1 hi.norm
    (hd.const_mul (M*Q^(-(1/4 : ℝ)))) (by
      intro v hv
      have hv0 : 0 < v := hq0.trans hv.1
      have he := mul_le_mul_of_nonneg_right
        (hR _ (mul_pos hQ0 hv0)) (abs_nonneg (linearWeightSlope θ v))
      change |actualSieveError (Q*v)| *|linearWeightSlope θ v| ≤ _ at he
      rw [Real.mul_rpow hQ0.le hv0.le] at he
      simpa only [Real.norm_eq_abs,abs_mul,quarterErrorDensity,mul_assoc] using he)
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun v : ℝ => actualSieveError (Q*v)*linearWeightSlope θ v) hq1
  rw [Real.norm_eq_abs] at hn
  have hI := hn.trans hm
  rw [intervalIntegral.integral_const_mul] at hI
  have hM := mul_le_mul_of_nonneg_left (quarterErrorMoment_subinterval hθ hθ2 hq0.le hq1)
    (show 0 ≤ M*Q^(-(1/4 : ℝ)) by positivity)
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
/-- Unconditional transfer of the imported actual quarter remainder through Abel weighting. -/
theorem actual_weighted_quarter_error {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    |weightedFiveRoughJ θ Q-weightedSieveMain θ Q| ≤
      (408/25)*Q^(-(1/4 : ℝ))*(linearWeight θ 1+quarterErrorMoment θ) := by
  exact weightedFiveRoughJ_quarter_error_bound (by norm_num)
    (fun _ hu => Certificate110Donor.actual_error_quarter hu) hθ hθ2 hQ

/-- Both estimates bound the same retained weighted sum and exact main term. -/
theorem actual_weighted_error_minimum {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    |weightedFiveRoughJ θ Q-weightedSieveMain θ Q| ≤
      min ((35437122/100000)*Q^(-(2/5 : ℝ))*
        (linearWeight θ 1+weightedErrorMoment θ))
        ((408/25)*Q^(-(1/4 : ℝ))*(linearWeight θ 1+quarterErrorMoment θ)) := by
  apply le_min _ (actual_weighted_quarter_error hθ hθ2 hQ)
  apply weightedFiveRoughJ_sharp_error_bound (by norm_num) _ hθ hθ2 hQ
  intro u hu
  exact (Certificate110Donor.actual_error_minimum hu).trans (min_le_left _ _)

/- Exact quarter-power moments adapted from KernelPolynomialIntegrals. -/
theorem powerRpow_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (fun v : ℝ => v^(-(1/4 : ℝ))*v^n) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
    (continuous_id.pow n).continuousOn

theorem powerRpow_integral (n : ℕ) :
    (∫ v in (0 : ℝ)..1, v^(-(1/4 : ℝ))*v^n) = 1/((n : ℝ)+3/4) := by
  have hr : (-1 : ℝ) < -(1/4 : ℝ)+(n : ℝ) := by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith
  have he : (∫ v in (0 : ℝ)..1, v^(-(1/4 : ℝ))*v^n) =
      ∫ v in (0 : ℝ)..1, v^(-(1/4 : ℝ)+(n : ℝ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with v hv
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    rw [Real.rpow_add hv.1,Real.rpow_natCast]
  rw [he,integral_rpow (Or.inl hr)]
  have hpos : (0 : ℝ) < -(1/4 : ℝ)+(n : ℝ)+1 := by linarith
  rw [Real.one_rpow,Real.zero_rpow hpos.ne']
  congr 1 <;> ring

theorem kernelPoly_rpow_integrable (c : ℕ → ℝ) (m : ℕ) :
    IntervalIntegrable (fun v : ℝ => v^(-(1/4 : ℝ))*kernelPoly c m v) volume 0 1 := by
  simp only [kernelPoly,Finset.mul_sum]
  have h := IntervalIntegrable.sum (Finset.range (m+1))
    (f:=fun k v => v^(-(1/4 : ℝ))*(c k*v^k)) (by
      intro k hk
      convert (powerRpow_intervalIntegrable k).const_mul (c k) using 1
      funext v; ring)
  convert h using 1
  funext v
  simp only [Finset.sum_apply]

theorem kernelPoly_rpow_integral (c : ℕ → ℝ) (m : ℕ) :
    (∫ v in (0 : ℝ)..1, v^(-(1/4 : ℝ))*kernelPoly c m v) =
      ∑ k ∈ Finset.range (m+1), c k/((k : ℝ)+3/4) := by
  simp only [kernelPoly,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have he : (fun v : ℝ => v^(-(1/4 : ℝ))*(c k*v^k)) = fun v => c k*(v^(-(1/4 : ℝ))*v^k) := by
      funext v; ring
    rw [he,intervalIntegral.integral_const_mul,powerRpow_integral]
    ring
  · intro k hk
    convert (powerRpow_intervalIntegrable k).const_mul (c k) using 1
    funext v; ring

private theorem slope_abs {v : ℝ} (hv : 0 ≤ v) :
    |linearWeightSlope (111/100) v| = (100/111)/(1+89/222*v)^2 := by
  rw [abs_of_nonpos (linearWeightSlope_nonpos (by norm_num : (0:ℝ)<111/100)
    (by norm_num) hv)]
  unfold linearWeightSlope
  have hd := kernelDenom_pos (by norm_num : (0:ℝ)<111/100) (by norm_num) hv
  have he : (1:ℝ)+89/222*v>0 := by positivity
  unfold kernelDenom at *
  field_simp <;> ring

noncomputable def quarterWeightMass : ℝ :=
  linearWeight (111/100) 1+quarterErrorMoment (111/100)

theorem quarter_weight_mass_nonneg : 0 ≤ quarterWeightMass := by
  exact add_nonneg (linearWeight_bounds (by norm_num) (by norm_num) (by norm_num)).1.le
    (quarterErrorMoment_nonneg (by norm_num) (by norm_num))

theorem quarter_weight_mass_upper : quarterWeightMass ≤ (1258919634:ℝ)/10^9 := by
  have hi : IntervalIntegrable (fun v:ℝ => v^(-(1/4:ℝ))*((100/111)/(1+89/222*v)^2))
      volume 0 1 := by
    apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -(1/4))).mul_continuousOn
    apply continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
    exact pow_ne_zero 2 (by have := hv.1; positivity)
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    (kernelPoly_rpow_integrable Certificate75.slopeCoeff 16) (by
      intro v hv
      exact mul_le_mul_of_nonneg_left (Certificate75.slope_poly_upper hv.1) (Real.rpow_nonneg hv.1 _))
  rw [kernelPoly_rpow_integral] at hu
  unfold quarterWeightMass quarterErrorMoment quarterErrorDensity
  have he := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun v:ℝ => v^(-(1/4:ℝ))*|linearWeightSlope (111/100) v|)
    (g:=fun v:ℝ => v^(-(1/4:ℝ))*((100/111)/(1+89/222*v)^2)) (by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
      dsimp only
      rw [slope_abs hv.1])
  have hq : (111:ℚ)/311 + ∑ k ∈ Finset.range 17,
      ((100/111)*((k:ℚ)+1)*(-(89/222:ℚ))^k)/((k:ℚ)+3/4) ≤ 1258919634/10^9 := by decide +kernel
  have hR := (show ((111/311 + ∑ k ∈ Finset.range 17, ((100/111)*((k:ℚ)+1)*(-(89/222:ℚ))^k)/((k:ℚ)+3/4) : ℚ) : ℝ) ≤ ((1258919634/10^9 : ℚ) : ℝ) from Rat.cast_le.mpr hq)
  push_cast at hR
  have hw : linearWeight (111/100) 1 = (111:ℝ)/311 := by norm_num [linearWeight,kernelDenom]
  calc
    _ = 111/311 + _ := congrArg₂ (· + ·) hw he
    _ ≤ _ := (add_le_add_left hu ((111:ℝ)/311)).trans hR

end TwinBrunSieve.Certificate111Quarter
