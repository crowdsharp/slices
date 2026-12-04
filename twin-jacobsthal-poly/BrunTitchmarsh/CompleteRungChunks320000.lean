import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung320000_composite_chunk0 :
    compositeSieveChunk 1000000000000 320000 6 ((coprimeWheelPrimes 320000).drop 0) 1 1 = (543193207066,24515433483707767) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung320000_composite_chunk1 :
    compositeSieveChunk 1000000000000 320000 71 ((coprimeWheelPrimes 320000).drop 6) 1 1 = (298726786356,22701959822523477) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung320000_composite_chunk2 :
    compositeSieveChunk 1000000000000 320000 22 ((coprimeWheelPrimes 320000).drop 77) 1 1 = (2253529346,595653299250406) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung320000_composite_tail :
    compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 99) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
