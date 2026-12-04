import TwinJacobsthal.Pass210PackedCount

namespace TwinJacobsthal.Pass210
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem packed_count_20000000 : packedPrimeCount 20000000 17 (trialDivisors 6000) = 62256 := by
  decide +kernel

theorem packed_count_21048576 : packedPrimeCount 21048576 17 (trialDivisors 6000) = 62120 := by
  decide +kernel

end TwinJacobsthal.Pass210
