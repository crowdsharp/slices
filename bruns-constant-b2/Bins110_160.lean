import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block160 : (∑ i ∈ Finset.range 16, code110 (160+i+2)) = 39398655 := by decide +kernel
end TwinBrunSieve.Certificate110
