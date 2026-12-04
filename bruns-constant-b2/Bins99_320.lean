import BinsData99

namespace TwinBrunSieve.Certificate99
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block320 : (∑ i ∈ Finset.range 16, code99 (320+i+2)) = 15895922 := by decide +kernel
end TwinBrunSieve.Certificate99
