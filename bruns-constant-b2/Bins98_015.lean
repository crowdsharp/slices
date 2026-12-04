import BinsData98

namespace TwinBrunSieve.Certificate98
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem block15 : (∑ i ∈ Finset.range 15, code98 (15+i+2)) = 80431491 := by decide +kernel
end TwinBrunSieve.Certificate98
