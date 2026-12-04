import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung800000_composite_chunk0 :
    compositeSieveChunk 1000000000000 800000 1 ((coprimeWheelPrimes 800000).drop 0) 1 1 = (192104851891,18542851405064675) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_chunk1 :
    compositeSieveChunk 1000000000000 800000 2 ((coprimeWheelPrimes 800000).drop 1) 1 1 = (237154603442,23675899702805084) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_chunk2 :
    compositeSieveChunk 1000000000000 800000 4 ((coprimeWheelPrimes 800000).drop 3) 1 1 = (216180104441,23321510444898452) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_chunk3 :
    compositeSieveChunk 1000000000000 800000 11 ((coprimeWheelPrimes 800000).drop 7) 1 1 = (184447881393,22790421179552262) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_chunk4 :
    compositeSieveChunk 1000000000000 800000 33 ((coprimeWheelPrimes 800000).drop 18) 1 1 = (118057401952,22127078448787240) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_chunk5 :
    compositeSieveChunk 1000000000000 800000 99 ((coprimeWheelPrimes 800000).drop 51) 1 1 = (35924862129,14138918768066428) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung800000_composite_tail :
    compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 150) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
