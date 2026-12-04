import BinsData110

namespace TwinBrunSieve.Certificate110
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block400 : (∑ i ∈ Finset.range 16, code110 (400+i+2)) = 9542138 := by decide +kernel
end TwinBrunSieve.Certificate110
