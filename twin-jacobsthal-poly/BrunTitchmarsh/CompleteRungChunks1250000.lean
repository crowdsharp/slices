import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung1250000_composite_chunk0 :
    compositeSieveChunk 1000000000000 1250000 1 ((coprimeWheelPrimes 1250000).drop 0) 1 1 = (201381756116,28979044764879133) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk1 :
    compositeSieveChunk 1000000000000 1250000 1 ((coprimeWheelPrimes 1250000).drop 1) 1 1 = (148980189840,21870039510938503) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk2 :
    compositeSieveChunk 1000000000000 1250000 1 ((coprimeWheelPrimes 1250000).drop 2) 1 1 = (100341013045,15123445792654623) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk3 :
    compositeSieveChunk 1000000000000 1250000 2 ((coprimeWheelPrimes 1250000).drop 3) 1 1 = (143790943197,22437803372875829) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk4 :
    compositeSieveChunk 1000000000000 1250000 3 ((coprimeWheelPrimes 1250000).drop 5) 1 1 = (115924439104,19340672447779510) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk5 :
    compositeSieveChunk 1000000000000 1250000 6 ((coprimeWheelPrimes 1250000).drop 8) 1 1 = (120473881077,21641036637718696) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk6 :
    compositeSieveChunk 1000000000000 1250000 13 ((coprimeWheelPrimes 1250000).drop 14) 1 1 = (106974669199,22122745180894092) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk7 :
    compositeSieveChunk 1000000000000 1250000 27 ((coprimeWheelPrimes 1250000).drop 27) 1 1 = (72085372840,21786045812293288) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk8 :
    compositeSieveChunk 1000000000000 1250000 77 ((coprimeWheelPrimes 1250000).drop 54) 1 1 = (40825645155,22055220032027612) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_chunk9 :
    compositeSieveChunk 1000000000000 1250000 52 ((coprimeWheelPrimes 1250000).drop 131) 1 1 = (2811147527,2778261287232329) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1250000_composite_tail :
    compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 183) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
