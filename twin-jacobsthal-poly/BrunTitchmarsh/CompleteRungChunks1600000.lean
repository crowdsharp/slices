import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung1600000_composite_chunk0 :
    compositeSieveChunk 1000000000000 1600000 1 ((coprimeWheelPrimes 1600000).drop 0) 1 1 = (206510346940,37090585041295263) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk1 :
    compositeSieveChunk 1000000000000 1600000 1 ((coprimeWheelPrimes 1600000).drop 1) 1 1 = (152926958745,27997525354046921) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk2 :
    compositeSieveChunk 1000000000000 1600000 1 ((coprimeWheelPrimes 1600000).drop 2) 1 1 = (103129481014,19364802669373306) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk3 :
    compositeSieveChunk 1000000000000 1600000 1 ((coprimeWheelPrimes 1600000).drop 3) 1 1 = (84339572220,16168712496153791) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk4 :
    compositeSieveChunk 1000000000000 1600000 2 ((coprimeWheelPrimes 1600000).drop 4) 1 1 = (110010399725,21964264613429060) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk5 :
    compositeSieveChunk 1000000000000 1600000 3 ((coprimeWheelPrimes 1600000).drop 6) 1 1 = (100817631899,21300127590860663) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk6 :
    compositeSieveChunk 1000000000000 1600000 5 ((coprimeWheelPrimes 1600000).drop 9) 1 1 = (97123964479,21844018463604807) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk7 :
    compositeSieveChunk 1000000000000 1600000 9 ((coprimeWheelPrimes 1600000).drop 14) 1 1 = (87070824016,21438793109651754) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk8 :
    compositeSieveChunk 1000000000000 1600000 17 ((coprimeWheelPrimes 1600000).drop 23) 1 1 = (71745855113,22308592516705568) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk9 :
    compositeSieveChunk 1000000000000 1600000 31 ((coprimeWheelPrimes 1600000).drop 40) 1 1 = (48146896538,21858403496310731) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk10 :
    compositeSieveChunk 1000000000000 1600000 82 ((coprimeWheelPrimes 1600000).drop 71) 1 1 = (28831362175,22063316962671651) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_chunk11 :
    compositeSieveChunk 1000000000000 1600000 48 ((coprimeWheelPrimes 1600000).drop 153) 1 1 = (1967538773,2578055265582523) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung1600000_composite_tail :
    compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 201) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
