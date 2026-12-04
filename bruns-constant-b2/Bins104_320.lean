import BinsData104

namespace TwinBrunSieve.Certificate104
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block320 : (∑ i ∈ Finset.range 16, code104 (320+i+2)) = 15975994 := by decide +kernel
end TwinBrunSieve.Certificate104
