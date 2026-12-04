import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block64 : (∑ i ∈ Finset.range 16, code109 (64+i+2)) = 52826754 := by decide +kernel
end TwinBrunSieve.Certificate109
