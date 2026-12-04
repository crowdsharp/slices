import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung125000_composite_chunk0 :
    compositeSieveChunk 1000000000000 125000 67 ((coprimeWheelPrimes 125000).drop 0) 1 1 = (706293402109,17728892381641565) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung125000_composite_tail :
    compositeSieveTotals 1000000000000 125000 ((coprimeWheelPrimes 125000).drop 67) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
