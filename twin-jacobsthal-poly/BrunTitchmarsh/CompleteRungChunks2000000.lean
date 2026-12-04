import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung2000000_composite_chunk0 :
    compositeSieveChunk 1000000000000 2000000 1 ((coprimeWheelPrimes 2000000).drop 0) 1 1 = (211149499684,46368795452616726) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk1 :
    compositeSieveChunk 1000000000000 2000000 1 ((coprimeWheelPrimes 2000000).drop 1) 1 1 = (156492141335,34994465817893187) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk2 :
    compositeSieveChunk 1000000000000 2000000 1 ((coprimeWheelPrimes 2000000).drop 2) 1 1 = (105644175917,24201767793240626) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk3 :
    compositeSieveChunk 1000000000000 2000000 1 ((coprimeWheelPrimes 2000000).drop 3) 1 1 = (86457538106,20205727389316789) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk4 :
    compositeSieveChunk 1000000000000 2000000 1 ((coprimeWheelPrimes 2000000).drop 4) 1 1 = (65284198088,15661001186529813) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk5 :
    compositeSieveChunk 1000000000000 2000000 2 ((coprimeWheelPrimes 2000000).drop 5) 1 1 = (89825985754,22404383324710982) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk6 :
    compositeSieveChunk 1000000000000 2000000 3 ((coprimeWheelPrimes 2000000).drop 7) 1 1 = (87523627175,22956035401756051) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk7 :
    compositeSieveChunk 1000000000000 2000000 4 ((coprimeWheelPrimes 2000000).drop 10) 1 1 = (74145148021,20468114352621707) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk8 :
    compositeSieveChunk 1000000000000 2000000 7 ((coprimeWheelPrimes 2000000).drop 14) 1 1 = (75329887897,22163681204407222) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk9 :
    compositeSieveChunk 1000000000000 2000000 11 ((coprimeWheelPrimes 2000000).drop 21) 1 1 = (62491370033,21056129252016993) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk10 :
    compositeSieveChunk 1000000000000 2000000 18 ((coprimeWheelPrimes 2000000).drop 32) 1 1 = (49520162200,21594696044109588) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk11 :
    compositeSieveChunk 1000000000000 2000000 31 ((coprimeWheelPrimes 2000000).drop 50) 1 1 = (36385944321,21971420721860477) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk12 :
    compositeSieveChunk 1000000000000 2000000 66 ((coprimeWheelPrimes 2000000).drop 81) 1 1 = (23522169230,21958786629312000) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_chunk13 :
    compositeSieveChunk 1000000000000 2000000 72 ((coprimeWheelPrimes 2000000).drop 147) 1 1 = (4336605193,6442415609503839) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung2000000_composite_tail :
    compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 219) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
