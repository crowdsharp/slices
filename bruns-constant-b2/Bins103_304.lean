import BinsData103

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block304 : (∑ i ∈ Finset.range 16, code103 (304+i+2)) = 17675639 := by decide +kernel
end TwinBrunSieve.Certificate103
