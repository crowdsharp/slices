import Pass50IntervalMajorant

namespace TwinBrunSieve.Certificate51
open Set MeasureTheory Filter Topology ComplexConjugate
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50

noncomputable def triangleProfile (v : ℝ) : ℝ := max (1-|v|) 0

theorem triangleProfile_continuous : Continuous triangleProfile := by
  unfold triangleProfile
  fun_prop

theorem triangleProfile_even (v : ℝ) : triangleProfile (-v) = triangleProfile v := by
  simp [triangleProfile]

theorem triangleProfile_eq_zero {v : ℝ} (hv : 1 ≤ |v|) : triangleProfile v = 0 := by
  simp [triangleProfile,max_eq_right (sub_nonpos.mpr hv)]

theorem triangleProfile_eq_linear {v : ℝ} (hv : v ∈ Icc 0 1) : triangleProfile v = 1-v := by
  simp [triangleProfile,abs_of_nonneg hv.1,max_eq_left (sub_nonneg.mpr hv.2)]

theorem triangleProfile_zero : triangleProfile 0 = 1 := by norm_num [triangleProfile]

theorem triangleProfile_support_subset : Function.support triangleProfile ⊆ Ioc (-1 : ℝ) 1 := by
  intro v hv
  have h : |v| < 1 := by
    by_contra h
    exact hv (triangleProfile_eq_zero (le_of_not_gt h))
  exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem triangleProfile_hasCompactSupport : HasCompactSupport triangleProfile := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro v hv
  by_contra hn
  exact hv (Ioc_subset_Icc_self (triangleProfile_support_subset hn))

theorem triangleProfile_integrable : Integrable triangleProfile :=
  triangleProfile_continuous.integrable_of_hasCompactSupport triangleProfile_hasCompactSupport

/-- A compactly supported even real function reduces to a half-band integral. -/
theorem integral_even_unit_band {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ v, f (-v) = f v) (hs : Function.support f ⊆ Ioc (-1 : ℝ) 1) :
    (∫ v : ℝ, f v) = 2*(∫ v in (0 : ℝ)..1, f v) := by
  have hr := intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs
  have hn : (∫ v in (-1 : ℝ)..0, f v) = ∫ v in (0 : ℝ)..1, f v := by
    simpa only [he,neg_zero] using
      (intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)).symm
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1)
  rw [← hr,← ha,hn]
  ring

theorem triangleProfile_half_integral : (∫ v in (0 : ℝ)..1, triangleProfile v) = 1/2 := by
  have h : (∫ v in (0 : ℝ)..1, triangleProfile v) = ∫ v in (0 : ℝ)..1, 1-v := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact triangleProfile_eq_linear (by simpa only [uIcc_of_le zero_le_one] using hv)
  rw [h]
  have hd (v : ℝ) : HasDerivAt (fun u : ℝ => u-u^2/2) (1-v) v := by
    convert (hasDerivAt_id v).sub (((hasDerivAt_id v).pow 2).div_const 2) using 1 <;> dsimp only [id_eq] <;> ring
  have hc : Continuous (fun v : ℝ => 1-v) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hc.intervalIntegrable (μ := volume) 0 1)
  norm_num at hi ⊢
  exact hi

theorem triangleProfile_integral : (∫ v : ℝ, triangleProfile v) = 1 := by
  rw [integral_even_unit_band triangleProfile_continuous triangleProfile_even triangleProfile_support_subset,
    triangleProfile_half_integral]
  norm_num

noncomputable def triangleSpectrum (v : ℝ) : ℂ := triangleProfile v

theorem triangleSpectrum_continuous : Continuous triangleSpectrum :=
  Complex.continuous_ofReal.comp triangleProfile_continuous

theorem triangleSpectrum_integrable : Integrable triangleSpectrum := triangleProfile_integrable.ofReal

theorem triangleSpectrum_even (v : ℝ) : triangleSpectrum (-v) = triangleSpectrum v := by
  simp [triangleSpectrum,triangleProfile_even]

theorem triangleSpectrum_zero : triangleSpectrum 0 = 1 := by
  simp [triangleSpectrum,triangleProfile_zero]

theorem triangleSpectrum_eq_zero {v : ℝ} (hv : 1 ≤ |v|) : triangleSpectrum v = 0 := by
  simp [triangleSpectrum,triangleProfile_eq_zero hv]

end TwinBrunSieve.Certificate51
