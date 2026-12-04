import Pass61MixedCorrection

namespace TwinBrunSieve.Certificate62
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60 Certificate61

/-- Reflection of an integrable function does not require continuous chosen endpoint values. -/
theorem unit_interval_fold_integrable {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1) :
    (∫ v in (0 : ℝ)..1, f v) = ∫ v in (0 : ℝ)..(1/2 : ℝ), f v+f (1-v) := by
  have hl : IntervalIntegrable f volume 0 (1/2) := hi.mono_set (by
    rw [uIcc_of_le (by norm_num),uIcc_of_le zero_le_one]
    intro v hv; exact ⟨hv.1,by linarith [hv.2]⟩)
  have hr : IntervalIntegrable f volume (1/2) 1 := hi.mono_set (by
    rw [uIcc_of_le (by norm_num),uIcc_of_le zero_le_one]
    intro v hv; exact ⟨by linarith [hv.1],hv.2⟩)
  have hrc : IntervalIntegrable (fun v => f (1-v)) volume 0 (1/2) := by
    convert hr.symm.comp_sub_left 1 using 1 <;> norm_num
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), f (1-v)) = ∫ v in (1/2 : ℝ)..1, f v := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,← he,
    ← intervalIntegral.integral_add hl hrc]

theorem curvature_intervalIntegrable_subinterval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable profileCurvature volume a b :=
  curvature_intervalIntegrable.mono_set (by
    rw [uIcc_of_le hab,uIcc_of_le zero_le_one]
    intro v hv; exact ⟨ha.trans hv.1,hv.2.trans hb⟩)

theorem curvature_half_integral :
    (∫ v in (0 : ℝ)..(1/2 : ℝ), profileCurvature v) = 1-Real.pi^2/4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1/2)
    (slopeContinuous_continuousOn.mono (by intro v hv; exact ⟨hv.1,by linarith [hv.2]⟩))
    (fun v hv => slopeContinuous_hasDerivAt ⟨hv.1,by linarith [hv.2]⟩)
    (curvature_intervalIntegrable_subinterval (by norm_num) (by norm_num) (by norm_num))
  simpa only [slopeContinuous_eq (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1),vaalerJhatSlope_half,
    slopeContinuous_zero,sub_zero] using h

theorem curvatureMass_eq_twice_half :
    curvatureMass = 2*(∫ v in (0 : ℝ)..(1/2 : ℝ), |profileCurvature v|) := by
  rw [curvatureMass,unit_interval_fold_integrable curvature_intervalIntegrable.abs]
  simp_rw [curvature_reflect,abs_neg]
  have hi := (curvature_intervalIntegrable_subinterval (a := 0) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)).abs
  rw [intervalIntegral.integral_add hi hi]
  ring

end TwinBrunSieve.Certificate62
