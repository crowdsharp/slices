import Pass90IntegratedEnclosure
import Pass90EnclosureArithmetic

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate55 Certificate57
theorem refined_vaaler_energy_interval :
    (89865049 : ℝ)/10^8 < vaalerEnergyConstant ∧ vaalerEnergyConstant < (89870714 : ℝ)/10^8 := by
  obtain ⟨hl,hu⟩ := correction_integral_bounds
  rw [squareCorrection_integral] at hl hu
  apply constant_interval_of_grid_arithmetic _ _ hl hu
  · exact pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  · exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
end TwinBrunSieve.Certificate90Vaaler
