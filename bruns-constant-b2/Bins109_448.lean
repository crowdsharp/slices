import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block448 : (∑ i ∈ Finset.range 16, code109 (448+i+2)) = 7075609 := by decide +kernel
end TwinBrunSieve.Certificate109
