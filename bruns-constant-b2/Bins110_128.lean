import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block128 : (∑ i ∈ Finset.range 16, code110 (128+i+2)) = 41968270 := by decide +kernel
end TwinBrunSieve.Certificate110
