import Pass55LinearEnergy

namespace TwinBrunSieve.Certificate56
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate54 Certificate55

theorem profile_sine_intervalIntegrable (k : ℝ) :
    IntervalIntegrable (fun v => vaalerJhatContinuous v*Real.sin (k*v)) volume 0 1 :=
  profile_intervalIntegrable.mul_continuousOn (by fun_prop)

theorem curvature_sine_intervalIntegrable (k : ℝ) :
    IntervalIntegrable (fun v => profileCurvature v*Real.sin (k*v)) volume 0 1 :=
  curvature_intervalIntegrable.mul_continuousOn (by fun_prop)

/-- The endpoint contribution is exactly one. -/
theorem profile_sine_integration_by_parts (k : ℝ) :
    k*(∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.sin (k*v)) =
      1+(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.cos (k*v)) := by
  have hc : Continuous (fun v : ℝ => Real.cos (k*v)) := by fun_prop
  have hs : Continuous (fun v : ℝ => -k*Real.sin (k*v)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (u := vaalerJhatContinuous) (u' := slopeContinuous)
    (v := fun v => Real.cos (k*v)) (v' := fun v => -k*Real.sin (k*v))
    (by simpa using vaalerJhatContinuous_continuousOn) hc.continuousOn
    (by intro v hv; exact profile_hasDerivAt_completed (by simpa using hv))
    (by intro v _; simpa [mul_comm,neg_mul,mul_neg] using ((hasDerivAt_id v).const_mul k).cos)
    slopeContinuous_intervalIntegrable (hs.intervalIntegrable 0 1)
  have he : (fun v => vaalerJhatContinuous v*(-k*Real.sin (k*v))) =
      (fun v => -k*(vaalerJhatContinuous v*Real.sin (k*v))) := by funext v; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  simp only [vaalerJhatContinuous_one,vaalerJhatContinuous_zero,zero_mul,
    mul_zero,Real.cos_zero,one_mul,zero_sub,neg_mul] at h
  linarith

theorem slope_cosine_integration_by_parts (k : ℝ) :
    k*(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.cos (k*v)) =
      -(∫ v in (0 : ℝ)..1, profileCurvature v*Real.sin (k*v)) := by
  have hs : Continuous (fun v : ℝ => Real.sin (k*v)) := by fun_prop
  have hc : Continuous (fun v : ℝ => k*Real.cos (k*v)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (u := slopeContinuous) (u' := profileCurvature)
    (v := fun v => Real.sin (k*v)) (v' := fun v => k*Real.cos (k*v))
    (by simpa using slopeContinuous_continuousOn) hs.continuousOn
    (by intro v hv; exact slopeContinuous_hasDerivAt (by simpa using hv))
    (by intro v _; simpa [mul_comm] using ((hasDerivAt_id v).const_mul k).sin)
    curvature_intervalIntegrable (hc.intervalIntegrable 0 1)
  have he : (fun v => slopeContinuous v*(k*Real.cos (k*v))) =
      (fun v => k*(slopeContinuous v*Real.cos (k*v))) := by funext v; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  simpa only [slopeContinuous_one,slopeContinuous_zero,zero_mul,sub_self,zero_sub] using h

theorem profile_sine_second_identity (k : ℝ) :
    k^2*(∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.sin (k*v)) =
      k-(∫ v in (0 : ℝ)..1, profileCurvature v*Real.sin (k*v)) := by
  calc
    _ = k*(k*(∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.sin (k*v))) := by ring
    _ = k+k*(∫ v in (0 : ℝ)..1, slopeContinuous v*Real.cos (k*v)) := by
      rw [profile_sine_integration_by_parts]; ring
    _ = _ := by rw [slope_cosine_integration_by_parts]; ring

end TwinBrunSieve.Certificate56
