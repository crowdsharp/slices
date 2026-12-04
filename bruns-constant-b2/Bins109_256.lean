import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block256 : (∑ i ∈ Finset.range 16, code109 (256+i+2)) = 24173298 := by decide +kernel
end TwinBrunSieve.Certificate109
