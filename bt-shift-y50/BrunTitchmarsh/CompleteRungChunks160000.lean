import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung160000_composite_chunk0 :
    compositeSieveChunk 1000000000000 160000 74 ((coprimeWheelPrimes 160000).drop 0) 1 1 = (741888855899,23026798440030138) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung160000_composite_tail :
    compositeSieveTotals 1000000000000 160000 ((coprimeWheelPrimes 160000).drop 74) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
