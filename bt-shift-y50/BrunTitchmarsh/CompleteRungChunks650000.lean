import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung650000_composite_chunk0 :
    compositeSieveChunk 1000000000000 650000 2 ((coprimeWheelPrimes 650000).drop 0) 1 1 = (326326622033,26441874919602955) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung650000_composite_chunk1 :
    compositeSieveChunk 1000000000000 650000 4 ((coprimeWheelPrimes 650000).drop 2) 1 1 = (266963967062,23375758757060733) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung650000_composite_chunk2 :
    compositeSieveChunk 1000000000000 650000 13 ((coprimeWheelPrimes 650000).drop 6) 1 1 = (223324430078,22927168082657572) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung650000_composite_chunk3 :
    compositeSieveChunk 1000000000000 650000 52 ((coprimeWheelPrimes 650000).drop 19) 1 1 = (122175921718,22251313575098955) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung650000_composite_chunk4 :
    compositeSieveChunk 1000000000000 650000 64 ((coprimeWheelPrimes 650000).drop 71) 1 1 = (13025790795,5376657050793417) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung650000_composite_tail :
    compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 135) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
