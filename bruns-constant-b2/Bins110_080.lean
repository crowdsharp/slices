import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block80 : (∑ i ∈ Finset.range 16, code110 (80+i+2)) = 51036508 := by decide +kernel
end TwinBrunSieve.Certificate110
