import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung250000_composite_chunk0 :
    compositeSieveChunk 1000000000000 250000 13 ((coprimeWheelPrimes 250000).drop 0) 1 1 = (663944104430,25216115433451900) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung250000_composite_chunk1 :
    compositeSieveChunk 1000000000000 250000 78 ((coprimeWheelPrimes 250000).drop 13) 1 1 = (143412622978,11660042452322385) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung250000_composite_tail :
    compositeSieveTotals 1000000000000 250000 ((coprimeWheelPrimes 250000).drop 91) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
