import BinsData104

namespace TwinBrunSieve.Certificate104
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block80 : (∑ i ∈ Finset.range 16, code104 (80+i+2)) = 51259109 := by decide +kernel
end TwinBrunSieve.Certificate104
