import Pass59ProfileBounds

namespace TwinBrunSieve.Certificate59
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58

theorem squareCorrectionSlope_nonneg_right {v : ℝ} (hv : v ∈ Ico (1/2) 1) :
    0 ≤ squareCorrectionSlope v := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hw : 0 ≤ 1-v := by linarith [hv.2]
  have hj := profile_mem_Icc (show v ∈ Icc (0 : ℝ) 1 from ⟨hv0.le,hv.2.le⟩)
  have hjh := profile_le_half_right ⟨hv.1,hv.2.le⟩
  have hj2 : (vaalerJhatContinuous v)^2 ≤ 1/4 := by nlinarith [hj.1]
  have hprod : -(5/8 : ℝ) ≤ v*vaalerJhatContinuous v*slopeContinuous v := by
    by_cases hm : v ≤ 3/4
    · have hs := slope_lower_middle ⟨hv.1,hm⟩
      have hm1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ v*vaalerJhatContinuous v from mul_nonneg hv0.le hj.1)
      have hvw : v*(1-v) ≤ 1/4 := by nlinarith [sq_nonneg (v-1/2)]
      have hjw := mul_le_mul_of_nonneg_left hjh (show 0 ≤ v*(1-v) by positivity)
      nlinarith
    · have hs := slope_lower_right ⟨by linarith, hv.2⟩
      have hm1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ v*vaalerJhatContinuous v from mul_nonneg hv0.le hj.1)
      have hvw : v*(1-v) ≤ 3/16 := by
        have h := mul_nonneg (show 0 ≤ v-3/4 by linarith) (show 0 ≤ v-1/4 by linarith)
        nlinarith
      have hjw := mul_le_mul_of_nonneg_left hjh (show 0 ≤ v*(1-v) by positivity)
      nlinarith
  unfold squareCorrectionSlope squareProfileSlope squareProfile
  apply div_nonneg _ (pow_nonneg hv0.le 3)
  nlinarith

theorem squareCorrectionSlope_nonneg {v : ℝ} (hv : v ∈ Icc 0 1) :
    0 ≤ squareCorrectionSlope v := by
  rcases eq_or_lt_of_le hv.1 with hz|hz
  · subst v; simp [squareCorrectionSlope]
  rcases lt_or_eq_of_le hv.2 with h1|h1
  · by_cases hh : v ≤ 1/2
    · exact squareCorrectionSlope_nonneg_half ⟨hz,hh⟩
    · exact squareCorrectionSlope_nonneg_right ⟨(lt_of_not_ge hh).le,h1⟩
  · subst v
    simp [squareCorrectionSlope,squareProfileSlope_endpoints.2,squareProfile_endpoints.2]

theorem squareCorrection_monotoneOn : MonotoneOn squareCorrection (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) squareCorrection_continuousOn
  · intro v hv
    exact (squareCorrection_hasDerivAt (by simpa using hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' : v ∈ Ioo (0 : ℝ) 1 := by simpa using hv
    rw [(squareCorrection_hasDerivAt hv').deriv]
    exact squareCorrectionSlope_nonneg (Ioo_subset_Icc_self hv')

theorem squareCorrectionSlope_integral :
    (∫ v in (0 : ℝ)..1, squareCorrectionSlope v) = 2*Real.pi^2/3-1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    squareCorrection_continuousOn (fun v hv => squareCorrection_hasDerivAt hv)
    squareCorrectionSlope_intervalIntegrable
  rw [squareCorrection_endpoints.1,squareCorrection_endpoints.2] at h
  convert h using 1 <;> ring

/-- The boundary at frequency one cancels between the compact correction and its tail. -/
theorem correctionExtension_cosine_derivative_identity (k : ℝ) :
    k*(∫ v : ℝ, correctionExtension v*Real.cos (k*v)) =
      -(∫ v in (0 : ℝ)..1, squareCorrectionSlope v*Real.sin (k*v))-
      2*(∫ v in Ioi (1 : ℝ), (1/v^3)*Real.sin (k*v)) := by
  rw [correctionExtension_cosine_split,mul_sub,squareCorrection_cosine_identity,
    inverse_square_cosine_identity]
  ring

end TwinBrunSieve.Certificate59
