import Pass74Laurent
import Pass74Kernel

namespace TwinBrunSieve.Certificate74
open Certificate72 (constantCoefficient etaRatio)

/-- The constant and linear coefficients of the Abel polynomial at θ = 111/100. -/
noncomputable def abelLinear : ℝ := etaRatio - 2*linearKernelIntegral (111/100)
noncomputable def abelConstant : ℝ := constantCoefficient/(kernelMoment 0/2) -
  etaRatio*linearKernelIntegral (111/100) - 2*linearKernelLogIntegral (111/100)

theorem constant_ratio_enclosure : (838883:ℝ)/10^5 ≤ constantCoefficient/(kernelMoment 0/2) ∧
    constantCoefficient/(kernelMoment 0/2) ≤ (838977:ℝ)/10^5 := by
  constructor
  · apply (le_div_iff₀ laurent_leading_coefficient_pos).2
    linarith only [constant_coefficient_enclosure.1,Certificate73.leading_upper]
  · apply (div_le_iff₀ laurent_leading_coefficient_pos).2
    linarith only [constant_coefficient_enclosure.2,Certificate73.leading_lower]

theorem a7_lower : -(530192:ℝ)/10^5 ≤ (Real.log siftingScale)^2 -
    2*abelLinear*Real.log siftingScale + 4*abelConstant := by
  obtain ⟨il,iu⟩ := kernel_moment_enclosure
  obtain ⟨ll,lu⟩ := log_scale_enclosure
  have en := eta_ratio_upper.le
  have i0 : 0 ≤ linearKernelIntegral (111/100) := le_trans (by norm_num) il
  have l0 : 0 ≤ Real.log siftingScale := le_trans (by norm_num) ll
  have eI := mul_le_mul en iu i0 (by norm_num)
  have k : abelLinear ≤ (8181440847:ℝ)/10^9-2*(757562/1000000) := by
    unfold abelLinear
    linarith only [en,il]
  have kL := mul_le_mul k lu l0 (by norm_num)
  have l2 := pow_le_pow_left₀ (by norm_num) ll 2
  unfold abelConstant
  linarith only [eI,kL,l2,constant_ratio_enclosure.1,log_moment_enclosure.2,
    mul_assoc (2:ℝ) abelLinear (Real.log siftingScale)]

theorem a7_v31 : -(530377:ℝ)/10^5 ≤ (Real.log siftingScale)^2 -
    2*abelLinear*Real.log siftingScale + 4*abelConstant := by linarith only [a7_lower]

private theorem normalize_endpoint {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (4/a)*((2*a+b)/(111/100)) = 4*(2+b/a)/(111/100) := by
  field_simp [ha]
  <;> ring

theorem a9_upper : (4/(kernelMoment 0/2))*((2*(kernelMoment 0/2)+constantCoefficient)/(111/100))*
    Real.sqrt siftingScale ≤ (91604:ℝ)/1000 := by
  have hs : Real.sqrt siftingScale ≤ (244664:ℝ)/100000 := by
    apply (Real.sqrt_le_iff).2
    norm_num [siftingScale]
  have he : (4/(kernelMoment 0/2))*((2*(kernelMoment 0/2)+constantCoefficient)/(111/100)) =
      4*(2+constantCoefficient/(kernelMoment 0/2))/(111/100) := by
    exact normalize_endpoint laurent_leading_coefficient_pos.ne' _
  rw [he]
  have h : 4*(2+constantCoefficient/(kernelMoment 0/2))/(111/100) ≤
      4*(2+(838977:ℝ)/10^5)/(111/100) := by linarith only [constant_ratio_enclosure.2]
  exact (mul_le_mul h hs (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem a9_v31 : (4/(kernelMoment 0/2))*((2*(kernelMoment 0/2)+constantCoefficient)/(111/100))*
    Real.sqrt siftingScale ≤ (9161:ℝ)/100 := by linarith only [a9_upper]
end TwinBrunSieve.Certificate74
