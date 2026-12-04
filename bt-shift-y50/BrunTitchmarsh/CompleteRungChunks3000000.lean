import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.SplitSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals

theorem completeRung3000000_composite_chunk0 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 0) 1 1 = (219572954081,69547640489531056) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk1 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 1) 1 1 = (162974544150,52498573248071205) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk2 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 2) 1 1 = (110218388747,36305090472766324) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk3 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 3) 1 1 = (90307183868,30301494693306079) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk4 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 4) 1 1 = (68298330127,23482564202536889) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk5 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 5) 1 1 = (49930138080,17655911455573579) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk6 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 6) 1 1 = (44249625957,15918488093323687) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk7 :
    compositeSieveChunk 1000000000000 3000000 1 ((coprimeWheelPrimes 3000000).drop 7) 1 1 = (34796251378,12843226286243910) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk8 :
    compositeSieveChunk 1000000000000 3000000 2 ((coprimeWheelPrimes 3000000).drop 8) 1 1 = (57271969449,21658465292272025) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk9 :
    compositeSieveChunk 1000000000000 3000000 2 ((coprimeWheelPrimes 3000000).drop 10) 1 1 = (44294342109,17264156375881799) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk10 :
    compositeSieveChunk 1000000000000 3000000 3 ((coprimeWheelPrimes 3000000).drop 12) 1 1 = (48433183825,19523980614152882) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk11 :
    compositeSieveChunk 1000000000000 3000000 4 ((coprimeWheelPrimes 3000000).drop 15) 1 1 = (47471403452,19798853034129908) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk12 :
    compositeSieveChunk 1000000000000 3000000 6 ((coprimeWheelPrimes 3000000).drop 19) 1 1 = (47630378894,20920537014390798) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk13 :
    compositeSieveChunk 1000000000000 3000000 9 ((coprimeWheelPrimes 3000000).drop 25) 1 1 = (44830552218,21895192263172887) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk14 :
    compositeSieveChunk 1000000000000 3000000 12 ((coprimeWheelPrimes 3000000).drop 34) 1 1 = (36440087849,21180783897412176) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk15 :
    compositeSieveChunk 1000000000000 3000000 17 ((coprimeWheelPrimes 3000000).drop 46) 1 1 = (30532196879,21626601892145098) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk16 :
    compositeSieveChunk 1000000000000 3000000 25 ((coprimeWheelPrimes 3000000).drop 63) 1 1 = (24219252280,21731951339496424) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk17 :
    compositeSieveChunk 1000000000000 3000000 40 ((coprimeWheelPrimes 3000000).drop 88) 1 1 = (18529188961,22081153165536324) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk18 :
    compositeSieveChunk 1000000000000 3000000 93 ((coprimeWheelPrimes 3000000).drop 128) 1 1 = (12477712145,22025648048144601) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_chunk19 :
    compositeSieveChunk 1000000000000 3000000 44 ((coprimeWheelPrimes 3000000).drop 221) 1 1 = (756800388,1986913020996285) := by
  unfold compositeSieveChunk
  decide +kernel

theorem completeRung3000000_composite_tail :
    compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 265) 1 1 = (0,0) := by
  unfold compositeSieveTotals
  decide +kernel


end BrunTitchmarsh
