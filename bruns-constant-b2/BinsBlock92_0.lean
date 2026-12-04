import BinsData92

namespace TwinBrunSieve.Certificate92
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem bin_block_0 : (∑ i ∈ Finset.range 15, finiteCode (0+i+2))=0 := by decide +kernel
end TwinBrunSieve.Certificate92
