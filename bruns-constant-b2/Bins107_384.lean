import BinsData107

namespace TwinBrunSieve.Certificate107
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block384 : (∑ i ∈ Finset.range 16, code107 (384+i+2)) = 10537883 := by decide +kernel
end TwinBrunSieve.Certificate107
