import BinsData99

namespace TwinBrunSieve.Certificate99
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block400 : (∑ i ∈ Finset.range 16, code99 (400+i+2)) = 9512329 := by decide +kernel
end TwinBrunSieve.Certificate99
