import BinsData97

namespace TwinBrunSieve.Certificate97
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block240 : (∑ i ∈ Finset.range 15, code97 (240+i+2)) = 10305209 := by decide +kernel
end TwinBrunSieve.Certificate97
