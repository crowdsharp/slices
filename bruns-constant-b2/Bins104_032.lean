import BinsData104

namespace TwinBrunSieve.Certificate104
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block32 : (∑ i ∈ Finset.range 16, code104 (32+i+2)) = 60872250 := by decide +kernel
end TwinBrunSieve.Certificate104
