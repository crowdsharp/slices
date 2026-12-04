import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block48 : (∑ i ∈ Finset.range 16, code110 (48+i+2)) = 56866942 := by decide +kernel
end TwinBrunSieve.Certificate110
