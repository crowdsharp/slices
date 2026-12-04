import BinsData107

namespace TwinBrunSieve.Certificate107
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block32 : (∑ i ∈ Finset.range 16, code107 (32+i+2)) = 54804622 := by decide +kernel
end TwinBrunSieve.Certificate107
