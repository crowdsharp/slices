import Pass61CosineMoment

namespace TwinBrunSieve.Certificate61
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60

theorem kernelEnergy_le_refined_square {ell : ℝ} (hell : 0 ≤ ell) :
    kernelEnergy ell ≤ (129/320)*ell^2 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (kernelPart_sq_intervalIntegrable ell) (profile_square_intervalIntegrable.const_mul (ell^2)) (by
      intro v hv
      have hw : (windowSpectrum ell v)^2 ≤ ell^2 := by
        have h := (sq_le_sq₀ (abs_nonneg (windowSpectrum ell v)) hell).mpr (windowSpectrum_abs_le hell v)
        simpa only [sq_abs] using h
      dsimp only [kernelPart]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h
  have hm := mul_le_mul_of_nonneg_left profile_square_integral_le_129_320 (sq_nonneg ell)
  change kernelEnergy ell ≤ _ at h
  linarith

end TwinBrunSieve.Certificate61
