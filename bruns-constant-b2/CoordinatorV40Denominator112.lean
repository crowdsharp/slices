import CoordinatorV40Remainder112
import Pass89Constant

namespace TwinBrunSieve.Certificate112Counts
open Certificate112V40
open Certificate76 Certificate74 Certificate111Quarter
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable def v40Denominator (y : ℝ) : ℝ :=
  (Real.log y)^2+(975398/100000)*Real.log y-530077/100000-
    min ((81423/50)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ)))-
    (458/5)*y^(-(1/2:ℝ))

theorem v40_cutoff_log {y : ℝ} (hy : 0 < y) :
    Real.log (v40Cutoff y) = (Real.log y-Real.log v40Scale)/2 := by
  rw [v40Cutoff,Real.log_rpow (div_pos hy v40_scale_positive),
    Real.log_div hy.ne' v40_scale_positive.ne']
  ring

theorem v40_cutoff_reciprocal {y : ℝ} (hy : 0 < y) :
    1/v40Cutoff y = v40Scale^(1/2:ℝ)*y^(-(1/2:ℝ)) := by
  rw [v40Cutoff,one_div,← Real.rpow_neg (div_nonneg hy.le v40_scale_positive.le),
    Real.div_rpow hy.le v40_scale_positive.le,
    Real.rpow_neg v40_scale_positive.le,div_inv_eq_mul]
  exact mul_comm _ _

theorem v40_normalize_main (a b c I J θ : ℝ) {y : ℝ} (hy : 0 < y)
    (ha : a ≠ 0) (hθ : θ ≠ 0) :
    (4/a)*(a*(Real.log (v40Cutoff y))^2+
      (b-2*a*I)*Real.log (v40Cutoff y)+(c-b*I-2*a*J)-
      (2*a+c)/(θ*v40Cutoff y)) =
    (Real.log y)^2+(2*(b/a-2*I)-2*Real.log v40Scale)*Real.log y+
      ((Real.log v40Scale)^2-2*(b/a-2*I)*Real.log v40Scale+
        4*(c/a-b/a*I-2*J))-
      ((4/a)*((2*a+c)/θ)*Real.sqrt v40Scale)*y^(-(1/2:ℝ)) := by
  rw [v40_cutoff_log hy,
    show (2*a+c)/(θ*v40Cutoff y)=((2*a+c)/θ)*(1/v40Cutoff y) by ring,
    v40_cutoff_reciprocal hy,← Real.sqrt_eq_rpow]
  field_simp [ha,hθ] <;> ring

theorem normalization_factor : 4/actualSieveA2 = 48*twinConstant := by
  rw [actualSieveA2,laurent_leading_coefficient]
  simp [div_eq_mul_inv]
  <;> ring

end TwinBrunSieve.Certificate112Counts
