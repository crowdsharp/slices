import Pass90IntegratedEnclosure
import Pass90SmallRowsJoin
import Pass90SharpBands

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate53 Certificate54 Certificate55 Certificate61

theorem sharp_global_energy : ActualMajorantEnergyBound vaalerEnergyConstant := by
  intro l hl
  change centeredEnergy l ≤ l+vaalerEnergyConstant
  by_cases hs : l≤1/2
  · linarith only [centeredEnergy_le_short_half hl hs, manuscript_vaaler_constant.1]
  by_cases hm : l<143/100
  · linarith only [small_interval_energy (lt_of_not_ge hs) hm, manuscript_vaaler_constant.1]
  exact (sharp_energy_from_143 (le_of_not_gt hm)).le

end TwinBrunSieve.Certificate90Vaaler
