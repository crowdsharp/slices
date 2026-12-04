import Pass49KernelInversion
import Mathlib.MeasureTheory.Integral.Prod

namespace TwinBrunSieve.Certificate50
open Set MeasureTheory
open Certificate48 Certificate49

theorem realKernel_band_integral (x : ℝ) :
    realKernel x = 2*∫ v in (0 : ℝ)..1, bandProfile v*Real.cos (2*Real.pi*x*v) := by
  rw [realKernel_eq_half_cosine_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [bandProfile_eq_profile (by simpa only [uIcc_of_le zero_le_one] using hv)]

theorem signPrimitive_increment_integral (x : ℝ) :
    signPrimitive (x+1)-signPrimitive x = 2*∫ t in x..x+1, realKernel t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (realKernel_continuous.intervalIntegrable (μ := volume) 0 x)
    (realKernel_continuous.intervalIntegrable (μ := volume) x (x+1))
  dsimp only [signPrimitive]
  linarith

/-- Fubini on the compact frequency/spatial rectangle, with integrability proved. -/
theorem band_cosine_integral_swap (x : ℝ) :
    (∫ t in x..x+1, ∫ v in (0 : ℝ)..1, bandProfile v*Real.cos (2*Real.pi*t*v)) =
      ∫ v in (0 : ℝ)..1, ∫ t in x..x+1, bandProfile v*Real.cos (2*Real.pi*t*v) := by
  have hc : Continuous (fun p : ℝ × ℝ => bandProfile p.2*Real.cos (2*Real.pi*p.1*p.2)) := by
    exact (bandProfile_continuous.comp continuous_snd).mul (by fun_prop)
  have hi : IntegrableOn (fun p : ℝ × ℝ => bandProfile p.2*Real.cos (2*Real.pi*p.1*p.2))
      (Ioc x (x+1) ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact
    (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h := integral_integral_swap (μ := volume.restrict (Ioc x (x+1)))
    (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun t v => bandProfile v*Real.cos (2*Real.pi*t*v))
    (by rw [Measure.prod_restrict]; exact hi)
  simp_rw [intervalIntegral.integral_of_le (show x ≤ x+1 by linarith),
    intervalIntegral.integral_of_le zero_le_one]
  exact h

theorem signPrimitive_increment_frequency (x : ℝ) :
    signPrimitive (x+1)-signPrimitive x =
      4*∫ v in (0 : ℝ)..1, bandProfile v*(∫ t in x..x+1, Real.cos (2*Real.pi*t*v)) := by
  rw [signPrimitive_increment_integral]
  simp_rw [realKernel_band_integral]
  rw [intervalIntegral.integral_const_mul,band_cosine_integral_swap]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem cosine_unit_integral {v : ℝ} (hv : v ≠ 0) (x : ℝ) :
    (∫ t in x..x+1, Real.cos (2*Real.pi*t*v)) =
      (Real.sin (2*Real.pi*(x+1)*v)-Real.sin (2*Real.pi*x*v))/(2*Real.pi*v) := by
  have hk : 2*Real.pi*v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv
  have he : (fun t : ℝ => Real.cos (2*Real.pi*t*v)) =
      (fun t => Real.cos ((2*Real.pi*v)*t)) := by funext t; congr 1; ring
  rw [he,intervalIntegral.integral_comp_mul_left _ hk,integral_cos]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring_nf

/-- The sine factor cancels the apparent cotangent singularity in the interior. -/
theorem profile_times_cosine_integral {v : ℝ} (hv : v ∈ Ioo 0 1) (x : ℝ) :
    bandProfile v*(∫ t in x..x+1, Real.cos (2*Real.pi*t*v)) =
      ((1-v)*Real.cos (Real.pi*v)+Real.sin (Real.pi*v)/Real.pi)*
        Real.cos ((2*x+1)*Real.pi*v) := by
  rw [bandProfile_eq_profile ⟨hv.1.le,hv.2.le⟩,vaalerJhatContinuous_eq hv,
    cosine_unit_integral (ne_of_gt hv.1),Real.sin_sub_sin]
  rw [show (2*Real.pi*(x+1)*v-2*Real.pi*x*v)/2 = Real.pi*v by ring,
    show (2*Real.pi*(x+1)*v+2*Real.pi*x*v)/2 = (2*x+1)*Real.pi*v by ring]
  have hn := ne_of_gt (vaaler_sin_pos hv)
  have hv0 := ne_of_gt hv.1
  unfold vaalerJhatCore
  field_simp
  ring

theorem signPrimitive_increment_regular (x : ℝ) :
    signPrimitive (x+1)-signPrimitive x =
      4*∫ v in (0 : ℝ)..1,
        ((1-v)*Real.cos (Real.pi*v)+Real.sin (Real.pi*v)/Real.pi)*
          Real.cos ((2*x+1)*Real.pi*v) := by
  rw [signPrimitive_increment_frequency]
  congr 1
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne] with v hvne
  intro hv
  simp only [uIoc_of_le zero_le_one,mem_Ioc] at hv
  exact profile_times_cosine_integral ⟨hv.1,lt_of_le_of_ne hv.2 hvne⟩ x

end TwinBrunSieve.Certificate50
