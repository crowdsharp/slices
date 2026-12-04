import BinsData99

namespace TwinBrunSieve.Certificate99
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block48 : (∑ i ∈ Finset.range 16, code99 (48+i+2)) = 49939830 := by decide +kernel
end TwinBrunSieve.Certificate99
