import BinsData98

namespace TwinBrunSieve.Certificate98
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block120 : (∑ i ∈ Finset.range 15, code98 (120+i+2)) = 46789826 := by decide +kernel
end TwinBrunSieve.Certificate98
