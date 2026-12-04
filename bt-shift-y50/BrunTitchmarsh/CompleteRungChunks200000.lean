import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung200000_composite_chunk0 :
    compositeSieveChunk 1000000000000 200000 27 ((coprimeWheelPrimes 200000).drop 0) 1 1 = (729098034021,24714611573185191) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung200000_composite_chunk1 :
    compositeSieveChunk 1000000000000 200000 55 ((coprimeWheelPrimes 200000).drop 27) 1 1 = (45389801765,4439958738141278) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung200000_composite_tail :
    compositeSieveTotals 1000000000000 200000 ((coprimeWheelPrimes 200000).drop 82) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
