import BinsData103

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block16 : (∑ i ∈ Finset.range 16, code103 (16+i+2)) = 46813016 := by decide +kernel
end TwinBrunSieve.Certificate103
