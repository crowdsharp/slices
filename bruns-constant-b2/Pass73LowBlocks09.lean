import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_72

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch72 : (primeLogChunk47_576 ++ primeLogChunk47_577 ++ primeLogChunk47_578 ++ primeLogChunk47_579 ++ primeLogChunk47_580 ++ primeLogChunk47_581 ++ primeLogChunk47_582 ++ primeLogChunk47_583).foldl lowerStep 660161830430809484 = 660161830219141178 := by decide +kernel
theorem lowBatch73 : (primeLogChunk47_584 ++ primeLogChunk47_585 ++ primeLogChunk47_586 ++ primeLogChunk47_587 ++ primeLogChunk47_588 ++ primeLogChunk47_589 ++ primeLogChunk47_590 ++ primeLogChunk47_591).foldl lowerStep 660161830219141178 = 660161830011599950 := by decide +kernel
theorem lowBatch74 : (primeLogChunk47_592 ++ primeLogChunk47_593 ++ primeLogChunk47_594 ++ primeLogChunk47_595 ++ primeLogChunk47_596 ++ primeLogChunk47_597 ++ primeLogChunk47_598 ++ primeLogChunk47_599).foldl lowerStep 660161830011599950 = 660161829810255070 := by decide +kernel
theorem lowBatch75 : (primeLogChunk47_600 ++ primeLogChunk47_601 ++ primeLogChunk47_602 ++ primeLogChunk47_603).foldl lowerStep 660161829810255070 = 660161829711289879 := by decide +kernel
end TwinBrunSieve.Certificate73
