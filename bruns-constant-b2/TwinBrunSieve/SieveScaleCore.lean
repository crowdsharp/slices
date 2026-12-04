import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace TwinBrunSieve
noncomputable def siftingScale : ℝ := 748251/125000
noncomputable def siftingCutoff (y : ℝ) : ℝ := (y/siftingScale)^(1/2 : ℝ)

theorem siftingScale_positive : 0 < siftingScale := by norm_num [siftingScale]

theorem siftingCutoff_pos {y : ℝ} (hy : 0 < y) : 0 < siftingCutoff y :=
  Real.rpow_pos_of_pos (div_pos hy siftingScale_positive) _

theorem siftingCutoff_ge_one {y : ℝ} (hy : siftingScale ≤ y) : 1 ≤ siftingCutoff y :=
  Real.one_le_rpow ((one_le_div siftingScale_positive).mpr hy) (by norm_num)

end TwinBrunSieve
