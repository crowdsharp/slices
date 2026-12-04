import Pass53TwinCounting
import Pass52CutoffCoefficient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import TwinBrunSieve.SieveScaleCore

namespace TwinBrunSieve.Certificate53

theorem siftingCutoff_eq_explicit_sqrt (x : ℝ) :
    siftingCutoff x = Real.sqrt (x/(748251/125000)) := by
  rw [siftingCutoff,siftingScale,Real.sqrt_eq_rpow]

end TwinBrunSieve.Certificate53
