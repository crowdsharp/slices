import BinsData109

namespace TwinBrunSieve.Certificate109
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block160 : (∑ i ∈ Finset.range 16, code109 (160+i+2)) = 39323532 := by decide +kernel
end TwinBrunSieve.Certificate109
