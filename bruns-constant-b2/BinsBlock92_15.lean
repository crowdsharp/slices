import BinsData92

namespace TwinBrunSieve.Certificate92
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem bin_block_15 : (∑ i ∈ Finset.range 15, finiteCode (15+i+2))=23636022 := by decide +kernel
end TwinBrunSieve.Certificate92
