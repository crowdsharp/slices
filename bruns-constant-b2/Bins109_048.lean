import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block48 : (∑ i ∈ Finset.range 16, code109 (48+i+2)) = 56162548 := by decide +kernel
end TwinBrunSieve.Certificate109
