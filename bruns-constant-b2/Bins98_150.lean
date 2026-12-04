import BinsData98

namespace TwinBrunSieve.Certificate98
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block150 : (∑ i ∈ Finset.range 15, code98 (150+i+2)) = 31920541 := by decide +kernel
end TwinBrunSieve.Certificate98
