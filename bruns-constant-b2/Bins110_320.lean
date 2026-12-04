import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block320 : (∑ i ∈ Finset.range 16, code110 (320+i+2)) = 15966612 := by decide +kernel
end TwinBrunSieve.Certificate110
