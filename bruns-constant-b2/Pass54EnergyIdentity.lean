import Pass54CenteredSpectrum
import Pass53MajorantEnergyBridge

namespace TwinBrunSieve.Certificate54
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53

/-- The energy integral of the actual centered majorant. -/
noncomputable def centeredEnergy (ell : ℝ) : ℝ :=
  ∫ x : ℝ, (intervalMajorant (-ell/2) (ell/2) x)^2

/-- Parseval with continuity, integrability and bandwidth already discharged. -/
theorem centeredEnergy_eq_full_band {ell : ℝ} (hell : 0 ≤ ell) :
    centeredEnergy ell = ∫ v : ℝ, (centeredSpectrum ell v)^2 := by
  have h := bandlimited_parseval
    (Complex.continuous_ofReal.comp (intervalMajorant_continuous (-ell/2) (ell/2)))
    (intervalMajorant_integrable (by linarith : -ell/2 ≤ ell/2)).ofReal
    (fun v hv => centeredMajorant_fourier_eq_zero hell hv)
  change (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (intervalMajorant (-ell/2) (ell/2) x : ℂ)) v‖^2) =
    (∫ x : ℝ, ‖(intervalMajorant (-ell/2) (ell/2) x : ℂ)‖^2) at h
  simp_rw [centeredMajorant_fourier hell,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h.symm

/-- Exact compact real integral for the remaining uniform-energy problem. -/
theorem centeredEnergy_eq_half_band {ell : ℝ} (hell : 0 ≤ ell) :
    centeredEnergy ell = 2*(∫ v in (0 : ℝ)..1, (centeredSpectrum ell v)^2) := by
  rw [centeredEnergy_eq_full_band hell]
  apply integral_even_unit_band ((centeredSpectrum_continuous ell).pow 2)
  · intro v
    rw [centeredSpectrum_even]
  · intro v hv
    exact centeredSpectrum_support_subset ell (by intro he; exact hv (by simp only [he,zero_pow (by decide : 2 ≠ 0)]))

end TwinBrunSieve.Certificate54
