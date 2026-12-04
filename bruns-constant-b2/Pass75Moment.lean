import Pass75Slope

namespace TwinBrunSieve.Certificate75
open MeasureTheory
set_option maxHeartbeats 2000000
noncomputable def abelWeightMass : ℝ :=
  linearWeight (111/100) 1 +
    ∫ v in (0:ℝ)..1, v^(-(2/5:ℝ))*|deriv (linearWeight (111/100)) v|

private theorem derivative_abs {v : ℝ} (hv : 0 ≤ v) :
    |deriv (linearWeight (111/100)) v| = (100/111)/(1+89/222*v)^2 := by
  have h := (linearWeight_hasDerivAt (by norm_num : (0:ℝ)<111/100) (by norm_num) hv).deriv
  rw [h,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))]
  have hd := kernelDenom_pos (by norm_num : (0:ℝ)<111/100) (by norm_num) hv
  have he : (1:ℝ)+89/222*v>0 := by positivity
  unfold kernelDenom at *
  field_simp <;> ring

theorem abel_weight_mass_nonneg : 0 ≤ abelWeightMass := by
  unfold abelWeightMass
  apply add_nonneg (linearWeight_bounds (by norm_num) (by norm_num) (by norm_num)).1.le
  exact intervalIntegral.integral_nonneg (by norm_num) (fun v hv =>
    mul_nonneg (Real.rpow_nonneg hv.1 _) (abs_nonneg _))

theorem abel_weight_mass_upper : abelWeightMass ≤ (1527659523:ℝ)/10^9 := by
  have hi : IntervalIntegrable (fun v:ℝ => v^(-(2/5:ℝ))*((100/111)/(1+89/222*v)^2))
      volume 0 1 := by
    apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -(2/5))).mul_continuousOn
    apply continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
    exact pow_ne_zero 2 (by have := hv.1; positivity)
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    (kernelPoly_rpow_integrable slopeCoeff 16) (by
      intro v hv
      exact mul_le_mul_of_nonneg_left (slope_poly_upper hv.1) (Real.rpow_nonneg hv.1 _))
  rw [kernelPoly_rpow_integral] at hu
  unfold abelWeightMass
  have he := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun v:ℝ => v^(-(2/5:ℝ))*|deriv (linearWeight (111/100)) v|)
    (g:=fun v:ℝ => v^(-(2/5:ℝ))*((100/111)/(1+89/222*v)^2)) (by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
      dsimp only
      rw [derivative_abs hv.1])
  have hq : (111:ℚ)/311 + ∑ k ∈ Finset.range 17,
      ((100/111)*((k:ℚ)+1)*(-(89/222:ℚ))^k)/((k:ℚ)+3/5) ≤ 1527659523/10^9 := by decide +kernel
  have hR := (show ((111/311 + ∑ k ∈ Finset.range 17, ((100/111)*((k:ℚ)+1)*(-(89/222:ℚ))^k)/((k:ℚ)+3/5) : ℚ) : ℝ) ≤ ((1527659523/10^9 : ℚ) : ℝ) from Rat.cast_le.mpr hq)
  push_cast at hR
  have hw : linearWeight (111/100) 1 = (111:ℝ)/311 := by norm_num [linearWeight,kernelDenom]
  calc
    _ = 111/311 + _ := congrArg₂ (· + ·) hw he
    _ ≤ _ := (add_le_add_left hu ((111:ℝ)/311)).trans hR
end TwinBrunSieve.Certificate75
