import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung400000_composite_chunk0 :
    compositeSieveChunk 1000000000000 400000 4 ((coprimeWheelPrimes 400000).drop 0) 1 1 = (467153129134,25171450757664964) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung400000_composite_chunk1 :
    compositeSieveChunk 1000000000000 400000 21 ((coprimeWheelPrimes 400000).drop 4) 1 1 = (332600943373,22868631997211540) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung400000_composite_chunk2 :
    compositeSieveChunk 1000000000000 400000 86 ((coprimeWheelPrimes 400000).drop 25) 1 1 = (77972996627,12374761969604679) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung400000_composite_tail :
    compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 111) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
