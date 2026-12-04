import Pass70Strict

namespace TwinBrunSieve.Certificate70
open Certificate53 Certificate69

/-- D is compared with the actual weighted denominator, in manuscript units. -/
theorem denominator_transfer_iff {y D C : ℝ} (hy : siftingScale ≤ y) (hD : 0 < D) :
    intervalSieveBound (siftingCutoff y) y ≤ 8*C*y/D ↔
    D ≤ 48*C*kernelSum y := by
  have hy0 := siftingScale_positive.trans_le hy
  have hJ := kernelSum_pos hy
  rw [intervalSieveBound_eq_kernel hy0, div_le_div_iff₀ (by positivity) hD]
  calc
    y*D ≤ 8*C*y*(6*kernelSum y) ↔
      y*D ≤ y*(48*C*kernelSum y) := by ring_nf
    _ ↔ _ := mul_le_mul_left hy0

theorem cutoff_ge_three {y : ℝ} (hy : 500000000000 ≤ y) : 3 ≤ siftingCutoff y := by
  rw [siftingCutoff_eq_explicit_sqrt]
  apply Real.le_sqrt_of_sq_le
  linarith only [hy]

end TwinBrunSieve.Certificate70
