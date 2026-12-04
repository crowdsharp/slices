import Pass65CertifiedBands

namespace TwinBrunSieve.Certificate66
open Set MeasureTheory
open Certificate48 Certificate49 Certificate55 Certificate56 Certificate58 Certificate59 Certificate64

private theorem half_subset : Icc (1/2 : ℝ) 1 ⊆ Icc 0 1 :=
  Icc_subset_Icc_left (by norm_num)

private theorem half_interior {v : ℝ} (hv : v ∈ interior (Icc (1/2 : ℝ) 1)) :
    v ∈ Ioo (0 : ℝ) 1 := by
  rw [interior_Icc] at hv
  exact ⟨by linarith [hv.1],hv.2⟩

theorem slope_monotone_right : MonotoneOn slopeContinuous (Icc (1/2) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (slopeContinuous_continuousOn.mono half_subset)
  · intro v hv
    exact (slopeContinuous_hasDerivAt (half_interior hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [(slopeContinuous_hasDerivAt (half_interior hv)).deriv]
    rw [interior_Icc] at hv
    have h := curvature_nonpos_left (v := 1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩
    rwa [curvature_reflect,neg_nonpos] at h

theorem profile_convex_right : ConvexOn ℝ (Icc (1/2) 1) vaalerJhatContinuous := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (vaalerJhatContinuous_continuousOn.mono half_subset)
  · intro v hv
    exact (profile_hasDerivAt_completed (half_interior hv)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(profile_hasDerivAt_completed (half_interior hx)).deriv,
      (profile_hasDerivAt_completed (half_interior hy)).deriv]
    exact slope_monotone_right (interior_subset hx) (interior_subset hy) hxy

theorem profile_le_chord_right {v : ℝ} (hv : v ∈ Icc (1/2) 1) :
    vaalerJhatContinuous v ≤ 1-v := by
  have h := profile_convex_right.2 (by norm_num : (1/2 : ℝ) ∈ Icc (1/2) 1)
    (by norm_num : (1 : ℝ) ∈ Icc (1/2) 1) (show 0 ≤ 2*(1-v) by linarith [hv.2])
    (show 0 ≤ 2*v-1 by linarith [hv.1]) (by ring)
  simp only [smul_eq_mul,vaalerJhatContinuous_one,vaalerJhatContinuous_eq (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1),
    vaalerJhatCore_half] at h
  rw [show 2*(1-v)*(1/2)+(2*v-1)*1=v by ring] at h
  linarith

theorem squareCorrectionSlope_ge_two_right {v : ℝ} (hv : v ∈ Icc (1/2) 1) :
    2 ≤ squareCorrectionSlope v := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hj := (profile_mem_Icc (half_subset hv)).1
  have hc := profile_le_chord_right hv
  have hs := slope_monotone_right (by norm_num : (1/2 : ℝ) ∈ Icc (1/2) 1) hv hv.1
  rw [slopeContinuous_eq (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1),vaalerJhatSlope_half] at hs
  have hs' : -(3/2 : ℝ) ≤ slopeContinuous v := by linarith [pi_sq_lt_ten]
  have h1 := mul_le_mul_of_nonneg_left hs' (mul_nonneg hv0.le hj)
  have h2 := mul_le_mul_of_nonneg_left hc hv0.le
  have h3 := pow_le_pow_left₀ hj hc 2
  have h4 := mul_nonneg (mul_nonneg hv0.le (show 0 ≤ 1-v by linarith [hv.2])) (show 0 ≤ 2*v+1 by linarith)
  unfold squareCorrectionSlope squareProfileSlope squareProfile
  apply (le_div_iff₀ (pow_pos hv0 3)).mpr
  nlinarith only [h1,h2,h3,h4]

end TwinBrunSieve.Certificate66
