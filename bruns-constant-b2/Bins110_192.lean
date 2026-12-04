import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block192 : (∑ i ∈ Finset.range 16, code110 (192+i+2)) = 34883546 := by decide +kernel
end TwinBrunSieve.Certificate110
