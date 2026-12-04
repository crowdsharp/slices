import BinsData103

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block336 : (∑ i ∈ Finset.range 16, code103 (336+i+2)) = 14347401 := by decide +kernel
end TwinBrunSieve.Certificate103
