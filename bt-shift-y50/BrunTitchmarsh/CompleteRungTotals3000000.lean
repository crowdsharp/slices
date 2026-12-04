import BrunTitchmarsh.CompleteRungChunks3000000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung3000000_composite_arithmetic : ((219572954081,69547640489531056) + ((162974544150,52498573248071205) + ((110218388747,36305090472766324) + ((90307183868,30301494693306079) + ((68298330127,23482564202536889) + ((49930138080,17655911455573579) + ((44249625957,15918488093323687) + ((34796251378,12843226286243910) + ((57271969449,21658465292272025) + ((44294342109,17264156375881799) + ((48433183825,19523980614152882) + ((47471403452,19798853034129908) + ((47630378894,20920537014390798) + ((44830552218,21895192263172887) + ((36440087849,21180783897412176) + ((30532196879,21626601892145098) + ((24219252280,21731951339496424) + ((18529188961,22081153165536324) + ((12477712145,22025648048144601) + ((756800388,1986913020996285) + ((0,0) : ℕ × ℕ))))))))))))))))))))) = (1193234484837,490247224899083936) := by decide +kernel

theorem completeRung3000000_composite_certificate :
    compositeSieveTotals 1000000000000 3000000 (coprimeWheelPrimes 3000000) 1 1 = (1193234484837,490247224899083936) := by
  have h0 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 0) 1 1 =
      (219572954081,69547640489531056) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 1) 1 1 =
      (162974544150,52498573248071205) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 2) 1 1 =
      (110218388747,36305090472766324) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 3) 1 1 =
      (90307183868,30301494693306079) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 4) 1 1 =
      (68298330127,23482564202536889) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 5) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 5) 1 1 =
      (49930138080,17655911455573579) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 6) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 6) 1 1 =
      (44249625957,15918488093323687) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 7) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 7) 1 1 =
      (34796251378,12843226286243910) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 8) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk7
  have h8 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 8) 1 1 =
      (57271969449,21658465292272025) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 10) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk8
  have h9 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 10) 1 1 =
      (44294342109,17264156375881799) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 12) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk9
  have h10 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 12) 1 1 =
      (48433183825,19523980614152882) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 15) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk10
  have h11 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 15) 1 1 =
      (47471403452,19798853034129908) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 19) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk11
  have h12 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 19) 1 1 =
      (47630378894,20920537014390798) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 25) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk12
  have h13 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 25) 1 1 =
      (44830552218,21895192263172887) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 34) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk13
  have h14 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 34) 1 1 =
      (36440087849,21180783897412176) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 46) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk14
  have h15 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 46) 1 1 =
      (30532196879,21626601892145098) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 63) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk15
  have h16 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 63) 1 1 =
      (24219252280,21731951339496424) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 88) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk16
  have h17 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 88) 1 1 =
      (18529188961,22081153165536324) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 128) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk17
  have h18 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 128) 1 1 =
      (12477712145,22025648048144601) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 221) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk18
  have h19 : compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 221) 1 1 =
      (756800388,1986913020996285) + compositeSieveTotals 1000000000000 3000000 ((coprimeWheelPrimes 3000000).drop 265) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 3000000) (by decide)
      completeRung3000000_composite_chunk19
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 (sieveTotals_step h8 (sieveTotals_step h9 (sieveTotals_step h10 (sieveTotals_step h11 (sieveTotals_step h12 (sieveTotals_step h13 (sieveTotals_step h14 (sieveTotals_step h15 (sieveTotals_step h16 (sieveTotals_step h17 (sieveTotals_step h18 (sieveTotals_step h19 completeRung3000000_composite_tail)))))))))))))))))))).trans completeRung3000000_composite_arithmetic)

theorem completeRung3000000_fast_totals_certificate :
    fastSieveTotals 1000000000000 3000000 (coprimeWheelPrimes 3000000) 1 1=(4013565998640,707063865562436789) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 3000000) (by decide)
    completeRung3000000_prime_summary.1 completeRung3000000_composite_certificate (by decide +kernel)

theorem completeRung3000000_prime_count_certificate :
    (coprimeBasePrimes 3000000).length=216816 := completeRung3000000_prime_summary.2

theorem completeRung3000000_raw_certificate :
    fastSieveTotals 1000000000000 3000000 (coprimeWheelPrimes 3000000) 1 1=(4013565998640,707063865562436789) ∧
      (coprimeBasePrimes 3000000).length=216816 :=
  ⟨completeRung3000000_fast_totals_certificate,completeRung3000000_prime_count_certificate⟩

end BrunTitchmarsh
