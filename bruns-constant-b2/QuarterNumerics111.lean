import QuarterMoment111
import Pass89Constant

namespace TwinBrunSieve.Certificate111Quarter
open MeasureTheory
open Certificate76

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable def v40Scale : ℝ := 14963473881/2500000000
noncomputable def v40Cutoff (y : ℝ) : ℝ := (y/v40Scale)^(1/2 : ℝ)
noncomputable def quarterCoefficient : ℝ :=
  48*twinConstant*(408/25)*quarterWeightMass*v40Scale^(1/8 : ℝ)

theorem v40_scale_positive : 0 < v40Scale := by norm_num [v40Scale]

theorem v40_cutoff_quarter_power {y : ℝ} (hy : 0 < y) :
    (v40Cutoff y)^(-(1/4 : ℝ)) = v40Scale^(1/8 : ℝ)*y^(-(1/8 : ℝ)) := by
  rw [v40Cutoff,← Real.rpow_mul (div_nonneg hy.le v40_scale_positive.le)]
  norm_num only [show (1/2:ℝ)*(-(1/4))=-(1/8) by norm_num]
  rw [Real.div_rpow hy.le v40_scale_positive.le,
    Real.rpow_neg v40_scale_positive.le,div_inv_eq_mul]
  exact mul_comm _ _

end TwinBrunSieve.Certificate111Quarter
