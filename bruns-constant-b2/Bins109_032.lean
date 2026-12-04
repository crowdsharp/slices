import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block32 : (∑ i ∈ Finset.range 16, code109 (32+i+2)) = 58383482 := by decide +kernel
end TwinBrunSieve.Certificate109
