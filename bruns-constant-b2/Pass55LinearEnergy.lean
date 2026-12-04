import Pass55TriangleEnergy
import Pass55EnergyProfiles

namespace TwinBrunSieve.Certificate55
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54

theorem windowSpectrum_sq_eq_sincSquare (ell v : ℝ) :
    (windowSpectrum ell v)^2 = ell^2*sincSquare (ell*v) := by
  by_cases hell : ell = 0
  · subst ell
    simp [windowSpectrum_length_zero]
  by_cases hv : v = 0
  · subst v
    simp [windowSpectrum_zero,sincSquare_zero]
  rw [windowSpectrum_of_ne ell hv,sincSquare_of_ne (mul_ne_zero hell hv)]
  field_simp
  <;> ring

theorem windowSpectrum_sq_integrable (ell : ℝ) :
    Integrable (fun v : ℝ => (windowSpectrum ell v)^2) := by
  by_cases hell : ell = 0
  · subst ell
    simp only [windowSpectrum_length_zero,zero_pow (by decide : 2 ≠ 0)]
    exact integrable_zero _ _ _
  simp_rw [windowSpectrum_sq_eq_sincSquare]
  exact (sincSquare_integrable.comp_mul_left' hell).const_mul (ell^2)

theorem windowSpectrum_sq_integral {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ v : ℝ, (windowSpectrum ell v)^2) = ell := by
  by_cases hz : ell = 0
  · subst ell
    simp [windowSpectrum_length_zero]
  simp_rw [windowSpectrum_sq_eq_sincSquare]
  rw [integral_const_mul,Measure.integral_comp_mul_left,sincSquare_integral]
  simp only [smul_eq_mul,mul_one,abs_of_nonneg (inv_nonneg.mpr hell)]
  field_simp
  <;> ring

theorem windowSpectrum_sq_half_integral {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ v in Ioi (0 : ℝ), (windowSpectrum ell v)^2) = ell/2 := by
  have he := integral_comp_neg_Ioi (0 : ℝ) (fun v => (windowSpectrum ell v)^2)
  simp only [windowSpectrum_even,neg_zero] at he
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    (windowSpectrum_sq_integrable ell).integrableOn
    (windowSpectrum_sq_integrable ell).integrableOn
  rw [windowSpectrum_sq_integral hell,← he] at hs
  linarith

end TwinBrunSieve.Certificate55
