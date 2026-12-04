import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block400 : (∑ i ∈ Finset.range 16, code109 (400+i+2)) = 9537311 := by decide +kernel
end TwinBrunSieve.Certificate109
