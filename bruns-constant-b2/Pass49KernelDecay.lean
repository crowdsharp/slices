import Pass49Curvature

namespace TwinBrunSieve.Certificate49
open Set MeasureTheory
open Certificate48

theorem profile_hasDerivAt_completed {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt vaalerJhatContinuous (slopeContinuous v) v := by
  rw [slopeContinuous_eq hv]
  exact profile_hasDerivAt hv

theorem profile_first_integration_by_parts (k : ℝ) :
    k*(∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.cos (k*v)) =
      -(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.sin (k*v)) := by
  have hs : Continuous (fun v : ℝ => Real.sin (k*v)) := by fun_prop
  have hc : Continuous (fun v : ℝ => k*Real.cos (k*v)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (u := vaalerJhatContinuous) (u' := slopeContinuous)
    (v := fun v => Real.sin (k*v)) (v' := fun v => k*Real.cos (k*v))
    (by simpa using vaalerJhatContinuous_continuousOn) hs.continuousOn
    (by intro v hv; exact profile_hasDerivAt_completed (by simpa using hv))
    (by intro v _; simpa [mul_comm] using ((hasDerivAt_id v).const_mul k).sin)
    slopeContinuous_intervalIntegrable (hc.intervalIntegrable 0 1)
  have he : (fun v => vaalerJhatContinuous v*(k*Real.cos (k*v))) =
      (fun v => k*(vaalerJhatContinuous v*Real.cos (k*v))) := by funext v; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  simpa only [vaalerJhatContinuous_one,vaalerJhatContinuous_zero,mul_zero,
    Real.sin_zero,zero_mul,one_mul,sub_zero,zero_sub] using h

theorem profile_second_integration_by_parts (k : ℝ) :
    k*(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.sin (k*v)) =
      ∫ v in (0 : ℝ)..1, profileCurvature v*Real.cos (k*v) := by
  have hc : Continuous (fun v : ℝ => Real.cos (k*v)) := by fun_prop
  have hs : Continuous (fun v : ℝ => -k*Real.sin (k*v)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (u := slopeContinuous) (u' := profileCurvature)
    (v := fun v => Real.cos (k*v)) (v' := fun v => -k*Real.sin (k*v))
    (by simpa using slopeContinuous_continuousOn) hc.continuousOn
    (by intro v hv; exact slopeContinuous_hasDerivAt (by simpa using hv))
    (by intro v _; simpa [mul_comm,neg_mul,mul_neg] using ((hasDerivAt_id v).const_mul k).cos)
    curvature_intervalIntegrable (hs.intervalIntegrable 0 1)
  have he : (fun v => slopeContinuous v*(-k*Real.sin (k*v))) =
      (fun v => -k*(slopeContinuous v*Real.sin (k*v))) := by funext v; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  simp only [slopeContinuous_one,slopeContinuous_zero,zero_mul,sub_self,zero_sub,neg_mul] at h
  exact neg_injective h

/-- A twice-integrated exact formula; all endpoint terms vanish by proved limits. -/
theorem realKernel_curvature_identity (x : ℝ) :
    (2*Real.pi*x)^2*realKernel x =
      -2*(∫ v in (0 : ℝ)..1, profileCurvature v*Real.cos (2*Real.pi*x*v)) := by
  rw [realKernel_eq_half_cosine_integral]
  calc
    _ = 2*(2*Real.pi*x)*((2*Real.pi*x)*
        (∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.cos (2*Real.pi*x*v))) := by ring
    _ = -2*((2*Real.pi*x)*(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.sin (2*Real.pi*x*v))) := by
      rw [profile_first_integration_by_parts]; ring
    _ = _ := by rw [profile_second_integration_by_parts]

noncomputable def curvatureMass : ℝ := ∫ v in (0 : ℝ)..1, |profileCurvature v|
noncomputable def decayConstant : ℝ := curvatureMass/(2*Real.pi^2)

theorem curvatureMass_nonneg : 0 ≤ curvatureMass :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => abs_nonneg _)

theorem curvature_cosine_integral_abs_le (k : ℝ) :
    |∫ v in (0 : ℝ)..1, profileCurvature v*Real.cos (k*v)| ≤ curvatureMass := by
  have hc : Continuous (fun v : ℝ => Real.cos (k*v)) := by fun_prop
  have hi := curvature_intervalIntegrable.mul_continuousOn hc.continuousOn
  calc
    _ ≤ ∫ v in (0 : ℝ)..1, |profileCurvature v*Real.cos (k*v)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ curvatureMass := by
      apply intervalIntegral.integral_mono_on zero_le_one hi.abs curvature_intervalIntegrable.abs
      intro v _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Quadratic decay with an explicitly defined finite curvature integral. -/
theorem realKernel_quadratic_bound (x : ℝ) :
    x^2*|realKernel x| ≤ decayConstant := by
  have h := congrArg abs (realKernel_curvature_identity x)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num] at h
  have hb := curvature_cosine_integral_abs_le (2*Real.pi*x)
  change _ ≤ curvatureMass/(2*Real.pi^2)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2*Real.pi^2)).mpr
  nlinarith

/-- A globally integrable envelope, including the origin. -/
theorem realKernel_envelope (x : ℝ) :
    |realKernel x| ≤ (1+decayConstant)/(1+x^2) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1+x^2)).mpr
  have h := realKernel_quadratic_bound x
  have h1 := realKernel_abs_le_one x
  nlinarith

end TwinBrunSieve.Certificate49
