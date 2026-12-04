import BinsData104

namespace TwinBrunSieve.Certificate104
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block400 : (∑ i ∈ Finset.range 16, code104 (400+i+2)) = 9546062 := by decide +kernel
end TwinBrunSieve.Certificate104
