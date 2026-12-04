import Pass75Coefficient

namespace TwinBrunSieve.Certificate76

/-! Substitution Q = sqrt(y/s) in the Abel lower bound. -/
theorem siftingCutoff_log {y : ℝ} (hy : 0 < y) :
    Real.log (siftingCutoff y) = (Real.log y-Real.log siftingScale)/2 := by
  rw [siftingCutoff,Real.log_rpow (div_pos hy siftingScale_positive),
    Real.log_div hy.ne' siftingScale_positive.ne']
  ring

theorem siftingCutoff_error_power {y : ℝ} (hy : 0 < y) :
    (siftingCutoff y)^(-(2/5 : ℝ)) = siftingScale^(1/5 : ℝ)*y^(-(1/5 : ℝ)) := by
  rw [siftingCutoff,← Real.rpow_mul (div_nonneg hy.le siftingScale_positive.le)]
  norm_num only [show (1/2 : ℝ)*(-(2/5))=-(1/5) by norm_num]
  rw [Real.div_rpow hy.le siftingScale_positive.le,
    Real.rpow_neg siftingScale_positive.le,div_inv_eq_mul]
  exact mul_comm _ _

theorem siftingCutoff_reciprocal {y : ℝ} (hy : 0 < y) :
    1/siftingCutoff y = siftingScale^(1/2 : ℝ)*y^(-(1/2 : ℝ)) := by
  rw [siftingCutoff,one_div,← Real.rpow_neg (div_nonneg hy.le siftingScale_positive.le),
    Real.div_rpow hy.le siftingScale_positive.le,
    Real.rpow_neg siftingScale_positive.le,div_inv_eq_mul]
  exact mul_comm _ _

theorem normalize_abel (a b c I J M W θ : ℝ) {y : ℝ} (hy : 0 < y)
    (ha : a ≠ 0) (hθ : θ ≠ 0) :
    (4/a)*(a*(Real.log (siftingCutoff y))^2 +
       (b-2*a*I)*Real.log (siftingCutoff y)+(c-b*I-2*a*J) -
       (2*a+c)/(θ*siftingCutoff y) - M*(siftingCutoff y)^(-(2/5:ℝ))*W) =
    (Real.log y)^2 + (2*(b/a-2*I)-2*Real.log siftingScale)*Real.log y +
      ((Real.log siftingScale)^2-2*(b/a-2*I)*Real.log siftingScale+
        4*(c/a-b/a*I-2*J)) -
      ((4/a)*M*W*siftingScale^(1/5:ℝ))*y^(-(1/5:ℝ)) -
      ((4/a)*((2*a+c)/θ)*Real.sqrt siftingScale)*y^(-(1/2:ℝ)) := by
  rw [siftingCutoff_log hy,siftingCutoff_error_power hy,
      show (2*a+c)/(θ*siftingCutoff y) = ((2*a+c)/θ)*(1/siftingCutoff y) by ring,
      siftingCutoff_reciprocal hy,← Real.sqrt_eq_rpow]
  field_simp [ha,hθ] <;> ring
end TwinBrunSieve.Certificate76
