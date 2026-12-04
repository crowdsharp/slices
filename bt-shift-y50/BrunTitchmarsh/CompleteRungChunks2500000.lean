import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung2500000_composite_chunk0 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 0) 1 1 = (215784547651,57955931560415862) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk1 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 1) 1 1 = (160060815933,43749630695019852) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk2 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 2) 1 1 = (108160233956,30249196897965983) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk3 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 3) 1 1 = (88578404832,25259951610569221) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk4 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 4) 1 1 = (66940860384,19565927621174680) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk5 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 5) 1 1 = (48901133709,14716832069808183) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk6 :
    compositeSieveChunk 1000000000000 2500000 1 ((coprimeWheelPrimes 2500000).drop 6) 1 1 = (43318034019,13265378309161881) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk7 :
    compositeSieveChunk 1000000000000 2500000 2 ((coprimeWheelPrimes 2500000).drop 7) 1 1 = (63267290790,20060474060471518) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk8 :
    compositeSieveChunk 1000000000000 2500000 3 ((coprimeWheelPrimes 2500000).drop 9) 1 1 = (70016723833,23024294662120113) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk9 :
    compositeSieveChunk 1000000000000 2500000 4 ((coprimeWheelPrimes 2500000).drop 12) 1 1 = (60153986761,20742257743569362) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk10 :
    compositeSieveChunk 1000000000000 2500000 6 ((coprimeWheelPrimes 2500000).drop 16) 1 1 = (58515937422,21240940417955906) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk11 :
    compositeSieveChunk 1000000000000 2500000 9 ((coprimeWheelPrimes 2500000).drop 22) 1 1 = (52643075976,21146849633060549) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk12 :
    compositeSieveChunk 1000000000000 2500000 14 ((coprimeWheelPrimes 2500000).drop 31) 1 1 = (45164119502,22185748177270456) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk13 :
    compositeSieveChunk 1000000000000 2500000 21 ((coprimeWheelPrimes 2500000).drop 45) 1 1 = (35240326682,22164345495597208) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk14 :
    compositeSieveChunk 1000000000000 2500000 33 ((coprimeWheelPrimes 2500000).drop 66) 1 1 = (25652397048,21697841951704618) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk15 :
    compositeSieveChunk 1000000000000 2500000 66 ((coprimeWheelPrimes 2500000).drop 99) 1 1 = (17627418917,21894075498152818) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_chunk16 :
    compositeSieveChunk 1000000000000 2500000 80 ((coprimeWheelPrimes 2500000).drop 165) 1 1 = (3841154934,7221323275692898) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2500000_composite_tail :
    compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 245) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
