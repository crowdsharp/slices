import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung500000_composite_chunk0 :
    compositeSieveChunk 1000000000000 500000 3 ((coprimeWheelPrimes 500000).drop 0) 1 1 = (406694959163,26394775993278438) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung500000_composite_chunk1 :
    compositeSieveChunk 1000000000000 500000 9 ((coprimeWheelPrimes 500000).drop 3) 1 1 = (309362295311,23003266321991599) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung500000_composite_chunk2 :
    compositeSieveChunk 1000000000000 500000 50 ((coprimeWheelPrimes 500000).drop 12) 1 1 = (181200494494,22405881393840034) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung500000_composite_chunk3 :
    compositeSieveChunk 1000000000000 500000 60 ((coprimeWheelPrimes 500000).drop 62) 1 1 = (14348604896,4505335075181127) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung500000_composite_tail :
    compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 122) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
