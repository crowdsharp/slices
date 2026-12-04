import TwinBrunSieve.VaalerFullEnergyIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace TwinBrunSieve.Certificate48
open Set MeasureTheory

/-- The completed profile retains complement symmetry, including both endpoints. -/
theorem profile_reflect {v : ℝ} (hv : v ∈ Icc 0 1) :
    vaalerJhatContinuous (1-v) = 1-vaalerJhatContinuous v := by
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst v
    simp [vaalerJhatContinuous_zero,vaalerJhatContinuous_one]
  rcases eq_or_lt_of_le hv.2 with h' | h'
  · subst v
    simp [vaalerJhatContinuous_zero,vaalerJhatContinuous_one]
  rw [vaalerJhatContinuous_eq ⟨by linarith,by linarith⟩,
    vaalerJhatContinuous_eq ⟨h,h'⟩,vaalerJhatCore_reflect]

theorem profile_mem_Icc {v : ℝ} (hv : v ∈ Icc 0 1) :
    vaalerJhatContinuous v ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst v
    simp [vaalerJhatContinuous_zero]
  rcases eq_or_lt_of_le hv.2 with h' | h'
  · subst v
    simp [vaalerJhatContinuous_one]
  rw [vaalerJhatContinuous_eq ⟨h,h'⟩]
  exact ⟨(vaalerJhatCore_mem_Ioo ⟨h,h'⟩).1.le,(vaalerJhatCore_mem_Ioo ⟨h,h'⟩).2.le⟩

theorem profile_pos {v : ℝ} (hv : v ∈ Ico 0 1) : 0 < vaalerJhatContinuous v := by
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst v
    rw [vaalerJhatContinuous_zero]
    norm_num
  rw [vaalerJhatContinuous_eq ⟨h,hv.2⟩]
  exact (vaalerJhatCore_mem_Ioo ⟨h,hv.2⟩).1

/-- Even, continuously completed frequency profile, zero outside the unit band. -/
noncomputable def bandProfile (v : ℝ) : ℝ :=
  vaalerJhatContinuous (min |v| 1)

theorem bandProfile_continuous : Continuous bandProfile := by
  apply vaalerJhatContinuous_continuousOn.comp_continuous
    (continuous_abs.min continuous_const)
  intro v
  exact ⟨le_min (abs_nonneg v) zero_le_one,min_le_right _ _⟩

theorem bandProfile_even (v : ℝ) : bandProfile (-v) = bandProfile v := by
  simp [bandProfile]

theorem bandProfile_eq_profile {v : ℝ} (hv : v ∈ Icc 0 1) :
    bandProfile v = vaalerJhatContinuous v := by
  simp only [bandProfile,abs_of_nonneg hv.1,min_eq_left hv.2]

theorem bandProfile_zero : bandProfile 0 = 1 := by
  simp [bandProfile,vaalerJhatContinuous_zero]

theorem bandProfile_eq_zero {v : ℝ} (hv : 1 ≤ |v|) : bandProfile v = 0 := by
  simp [bandProfile,min_eq_right hv,vaalerJhatContinuous_one]

theorem bandProfile_mem_Icc (v : ℝ) : bandProfile v ∈ Icc (0 : ℝ) 1 :=
  profile_mem_Icc ⟨le_min (abs_nonneg v) zero_le_one,min_le_right _ _⟩

theorem bandProfile_pos_iff (v : ℝ) : 0 < bandProfile v ↔ |v| < 1 := by
  constructor
  · intro h
    by_contra hn
    rw [bandProfile_eq_zero (le_of_not_gt hn)] at h
    exact lt_irrefl _ h
  · intro h
    simp only [bandProfile,min_eq_left h.le]
    exact profile_pos ⟨abs_nonneg v,h⟩

theorem bandProfile_support : Function.support bandProfile = Ioo (-1 : ℝ) 1 := by
  ext v
  rw [Function.mem_support,ne_comm,← (bandProfile_mem_Icc v).1.lt_iff_ne,bandProfile_pos_iff,abs_lt]
  simp only [mem_Ioo]

theorem bandProfile_hasCompactSupport : HasCompactSupport bandProfile := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro v hv
  apply bandProfile_eq_zero
  by_contra h
  have h' := abs_lt.mp (lt_of_not_ge h)
  exact hv ⟨h'.1.le,h'.2.le⟩

theorem bandProfile_integrable : Integrable bandProfile :=
  bandProfile_continuous.integrable_of_hasCompactSupport bandProfile_hasCompactSupport

theorem profile_intervalIntegrable : IntervalIntegrable vaalerJhatContinuous volume 0 1 :=
  vaalerJhatContinuous_continuousOn.intervalIntegrable_of_Icc zero_le_one

/-- Complement symmetry fixes the mass exactly, without numerical quadrature. -/
theorem profile_integral : (∫ v in (0 : ℝ)..1, vaalerJhatContinuous v) = 1/2 := by
  have hreflection : (∫ v in (0 : ℝ)..1, vaalerJhatContinuous (1-v)) =
      ∫ v in (0 : ℝ)..1, vaalerJhatContinuous v := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  have heq : (∫ v in (0 : ℝ)..1, vaalerJhatContinuous (1-v)) =
      ∫ v in (0 : ℝ)..1, 1-vaalerJhatContinuous v := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact profile_reflect (by simpa only [uIcc_of_le zero_le_one] using hv)
  rw [heq,intervalIntegral.integral_sub intervalIntegrable_const profile_intervalIntegrable] at hreflection
  norm_num at hreflection
  linarith

theorem bandProfile_half_integral : (∫ v in (0 : ℝ)..1, bandProfile v) = 1/2 := by
  rw [← profile_integral]
  apply intervalIntegral.integral_congr
  intro v hv
  exact bandProfile_eq_profile (by simpa only [uIcc_of_le zero_le_one] using hv)

/-- The even compactly supported profile has total mass exactly one. -/
theorem bandProfile_integral : (∫ v : ℝ, bandProfile v) = 1 := by
  have hs : Function.support bandProfile ⊆ Ioc (-1 : ℝ) 1 := by
    rw [bandProfile_support]
    exact Ioo_subset_Ioc_self
  have hrestrict := intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs
  have hneg : (∫ v in (-1 : ℝ)..0, bandProfile v) = 1/2 := by
    have h := intervalIntegral.integral_comp_neg bandProfile (a := (0 : ℝ)) (b := 1)
    simp only [bandProfile_even,neg_zero] at h
    rw [bandProfile_half_integral] at h
    exact h.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (bandProfile_continuous.intervalIntegrable (μ := volume) (-1) 0)
    (bandProfile_continuous.intervalIntegrable (μ := volume) 0 1)
  rw [hneg,bandProfile_half_integral] at hsplit
  rw [← hrestrict,← hsplit]
  norm_num

end TwinBrunSieve.Certificate48
