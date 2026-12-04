import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung1000000_composite_chunk0 :
    compositeSieveChunk 1000000000000 1000000 1 ((coprimeWheelPrimes 1000000).drop 0) 1 1 = (196739623386,23176467939614098) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk1 :
    compositeSieveChunk 1000000000000 1000000 1 ((coprimeWheelPrimes 1000000).drop 1) 1 1 = (145413791960,17495596943306267) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk2 :
    compositeSieveChunk 1000000000000 1000000 2 ((coprimeWheelPrimes 1000000).drop 2) 1 1 = (177706672105,22216149252984294) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk3 :
    compositeSieveChunk 1000000000000 1000000 4 ((coprimeWheelPrimes 1000000).drop 4) 1 1 = (172716118335,23296820696375293) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk4 :
    compositeSieveChunk 1000000000000 1000000 9 ((coprimeWheelPrimes 1000000).drop 8) 1 1 = (150919659787,22702087138483650) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk5 :
    compositeSieveChunk 1000000000000 1000000 22 ((coprimeWheelPrimes 1000000).drop 17) 1 1 = (109986370611,22016013576322173) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk6 :
    compositeSieveChunk 1000000000000 1000000 66 ((coprimeWheelPrimes 1000000).drop 39) 1 1 = (59446602583,22147955887019434) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_chunk7 :
    compositeSieveChunk 1000000000000 1000000 59 ((coprimeWheelPrimes 1000000).drop 105) 1 1 = (5707175098,4136748160769634) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1000000_composite_tail :
    compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 164) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
