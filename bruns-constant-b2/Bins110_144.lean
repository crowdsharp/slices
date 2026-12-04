import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block144 : (∑ i ∈ Finset.range 16, code110 (144+i+2)) = 40877640 := by decide +kernel
end TwinBrunSieve.Certificate110
