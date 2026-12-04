import Pass48RealKernel

namespace TwinBrunSieve.Certificate48
open Set MeasureTheory

/-- The actual inverse Fourier kernel has the expected cosine representation. -/
theorem realKernel_eq_half_cosine_integral (x : ℝ) :
    realKernel x = 2*∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.cos (2*Real.pi*x*v) := by
  let f : ℝ → ℝ := fun v => bandProfile v*Real.cos (2*Real.pi*x*v)
  have hc : Continuous f := bandProfile_continuous.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have heven (v : ℝ) : f (-v) = f v := by
    simp only [f,bandProfile_even,mul_neg,Real.cos_neg]
  have hs : Function.support f ⊆ Ioc (-1 : ℝ) 1 := by
    apply (Function.support_mul_subset_left _ _).trans
    rw [bandProfile_support]
    exact Ioo_subset_Ioc_self
  have hrestrict := intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs
  have hneg : (∫ v in (-1 : ℝ)..0, f v) = ∫ v in (0 : ℝ)..1, f v := by
    have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
    simpa only [heven,neg_zero] using h.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1)
  have hpos : (∫ v in (0 : ℝ)..1, f v) =
      ∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.cos (2*Real.pi*x*v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only [f]
    rw [bandProfile_eq_profile (by simpa only [uIcc_of_le zero_le_one] using hv)]
  rw [realKernel_eq_cosine_integral]
  change (∫ v : ℝ, f v) = _
  rw [← hrestrict,← hsplit,hneg,hpos]
  ring

end TwinBrunSieve.Certificate48
