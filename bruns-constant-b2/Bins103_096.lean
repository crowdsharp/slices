import BinsData103

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block96 : (∑ i ∈ Finset.range 16, code103 (96+i+2)) = 45886164 := by decide +kernel
end TwinBrunSieve.Certificate103
