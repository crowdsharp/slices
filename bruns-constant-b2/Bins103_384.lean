import BinsData103

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block384 : (∑ i ∈ Finset.range 16, code103 (384+i+2)) = 10538097 := by decide +kernel
end TwinBrunSieve.Certificate103
