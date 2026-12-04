import BrunTitchmarsh.WheelPrimeEnvelope
import BrunTitchmarsh.FiniteBridgeCells
import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters
import BrunTitchmarsh.OriginTransfer
import BrunTitchmarsh.ExtendedBridgeCells
import BrunTitchmarsh.SmallLengthCertificates

/-! Unconditional all-length inequalities at the manuscript's two sharp constants. -/
namespace BrunTitchmarsh

theorem primeCounting_weaken_shift {x y C D : ℝ} (hy : 0 ≤ y)
    (hC : 0 < Real.log y + C) (hCD : C ≤ D)
    (hbound : intervalPrimeCount x y < 2 * y / (Real.log y + D)) :
    intervalPrimeCount x y < 2 * y / (Real.log y + C) :=
  hbound.trans_le (div_le_div_of_nonneg_left (by positivity) hC (by linarith))

end BrunTitchmarsh
