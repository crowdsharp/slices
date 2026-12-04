import Pass55ProfileMoments

namespace TwinBrunSieve.Certificate55
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54

noncomputable def kernelPart (ell v : ℝ) : ℝ := windowSpectrum ell v*vaalerJhatContinuous v
noncomputable def trianglePart (ell v : ℝ) : ℝ := (1-v)*Real.cos (Real.pi*ell*v)
noncomputable def kernelEnergy (ell : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, (kernelPart ell v)^2
noncomputable def mixedEnergy (ell : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, 2*kernelPart ell v*trianglePart ell v
noncomputable def triangleEnergy (ell : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, (trianglePart ell v)^2

theorem kernelPart_continuousOn (ell : ℝ) : ContinuousOn (kernelPart ell) (Icc 0 1) :=
  (windowSpectrum_continuous ell).continuousOn.mul vaalerJhatContinuous_continuousOn

theorem trianglePart_continuous (ell : ℝ) : Continuous (trianglePart ell) := by
  unfold trianglePart
  fun_prop

theorem kernelPart_sq_intervalIntegrable (ell : ℝ) :
    IntervalIntegrable (fun v => (kernelPart ell v)^2) volume 0 1 :=
  ((kernelPart_continuousOn ell).pow 2).intervalIntegrable_of_Icc zero_le_one

theorem mixedPart_intervalIntegrable (ell : ℝ) :
    IntervalIntegrable (fun v => 2*kernelPart ell v*trianglePart ell v) volume 0 1 :=
  ((continuousOn_const.mul (kernelPart_continuousOn ell)).mul
    (trianglePart_continuous ell).continuousOn).intervalIntegrable_of_Icc zero_le_one

theorem trianglePart_sq_intervalIntegrable (ell : ℝ) :
    IntervalIntegrable (fun v => (trianglePart ell v)^2) volume 0 1 :=
  ((trianglePart_continuous ell).pow 2).intervalIntegrable _ _

theorem centeredSpectrum_eq_parts (ell : ℝ) {v : ℝ} (hv : v ∈ Icc 0 1) :
    centeredSpectrum ell v = kernelPart ell v+trianglePart ell v := by
  rw [centeredSpectrum,bandProfile_eq_profile hv,triangleProfile_eq_linear hv]
  unfold kernelPart trianglePart
  ring

/-- Exact three-term decomposition of the actual full-line energy.
The factor two from the two frequency halves is retained explicitly. -/
theorem centeredEnergy_eq_parts {ell : ℝ} (hell : 0 ≤ ell) :
    centeredEnergy ell = 2*(kernelEnergy ell+mixedEnergy ell+triangleEnergy ell) := by
  rw [centeredEnergy_eq_half_band hell]
  have he : (∫ v in (0 : ℝ)..1, (centeredSpectrum ell v)^2) =
      ∫ v in (0 : ℝ)..1, (kernelPart ell v)^2+
        2*kernelPart ell v*trianglePart ell v+(trianglePart ell v)^2 := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [centeredSpectrum_eq_parts ell (by simpa only [uIcc_of_le zero_le_one] using hv)]
    ring
  rw [he,intervalIntegral.integral_add
    ((kernelPart_sq_intervalIntegrable ell).add (mixedPart_intervalIntegrable ell))
    (trianglePart_sq_intervalIntegrable ell),
    intervalIntegral.integral_add (kernelPart_sq_intervalIntegrable ell) (mixedPart_intervalIntegrable ell)]
  rfl

end TwinBrunSieve.Certificate55
