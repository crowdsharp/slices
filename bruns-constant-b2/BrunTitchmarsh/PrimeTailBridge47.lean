import BrunTitchmarsh.GlobalStrongBounds
import BrunTitchmarsh.SelbergEta
import JacobsthalFormal.FastSharpLogEvaluatorV226
import JacobsthalFormal.PrimeTailBTComparisonV231
import JacobsthalFormal.PrimeTailNearBoundV230
import JacobsthalFormal.FastSharpLogV226
import BrunTitchmarsh.SelbergEtaBridge47

namespace BrunTitchmarsh
open JacobsthalFormal
set_option Elab.async false
set_option maxHeartbeats 0

theorem primeCountingLargeBT_verified47 : PrimeCountingLargeBT := by
  apply primeCountingLargeBT_iff_nat.mpr
  intro a y ha hy
  exact primeCounting_242_all_lengths ha hy

end BrunTitchmarsh
