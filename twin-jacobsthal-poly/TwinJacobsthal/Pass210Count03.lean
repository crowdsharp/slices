import TwinJacobsthal.Pass210PackedCount

namespace TwinJacobsthal.Pass210
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem packed_count_26291456 : packedPrimeCount 26291456 17 (trialDivisors 6000) = 61352 := by
  decide +kernel

theorem packed_count_27340032 : packedPrimeCount 27340032 17 (trialDivisors 6000) = 61195 := by
  decide +kernel

end TwinJacobsthal.Pass210
