import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block304 : (∑ i ∈ Finset.range 16, code110 (304+i+2)) = 17727241 := by decide +kernel
end TwinBrunSieve.Certificate110
