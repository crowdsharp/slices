import Pass58SquareSlope

namespace TwinBrunSieve.Certificate58
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57

theorem squareCorrectionSlope_integrable_left :
    IntervalIntegrable squareCorrectionSlope volume 0 (1/2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (squareCorrection_continuousOn.mono (by intro v hv; exact ⟨hv.1,by linarith [hv.2]⟩))
  · intro v hv
    exact squareCorrection_hasDerivAt ⟨hv.1,by linarith [hv.2]⟩
  · intro v hv
    exact squareCorrectionSlope_nonneg_half ⟨hv.1,hv.2.le⟩

theorem squareCorrection_half : squareCorrection (1/2) = -3 := by
  rw [squareCorrection_eq (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1),squareProfile,
    vaalerJhatContinuous_eq (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1),vaalerJhatCore_half]
  norm_num

theorem squareCorrectionSlope_continuous_right :
    ContinuousOn squareCorrectionSlope (Icc (1/2) 1) := by
  have hsub : Icc (1/2 : ℝ) 1 ⊆ Icc 0 1 := by intro v hv; exact ⟨by linarith [hv.1],hv.2⟩
  exact (((squareProfileSlope_continuousOn.mono hsub).mul continuousOn_id).sub
    (continuousOn_const.mul ((squareProfile_continuousOn.mono hsub).sub continuousOn_const))).div
      (continuousOn_id.pow 3) (by intro v hv; exact pow_ne_zero 3 (ne_of_gt (by linarith [hv.1])))

theorem squareCorrectionSlope_integrable_right :
    IntervalIntegrable squareCorrectionSlope volume (1/2) 1 :=
  squareCorrectionSlope_continuous_right.intervalIntegrable_of_Icc (by norm_num)

theorem squareCorrectionSlope_intervalIntegrable :
    IntervalIntegrable squareCorrectionSlope volume 0 1 :=
  squareCorrectionSlope_integrable_left.trans squareCorrectionSlope_integrable_right

end TwinBrunSieve.Certificate58
