import BrunTitchmarsh.CompleteRungChunks2000000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung2000000_composite_arithmetic : ((211149499684,46368795452616726) + ((156492141335,34994465817893187) + ((105644175917,24201767793240626) + ((86457538106,20205727389316789) + ((65284198088,15661001186529813) + ((89825985754,22404383324710982) + ((87523627175,22956035401756051) + ((74145148021,20468114352621707) + ((75329887897,22163681204407222) + ((62491370033,21056129252016993) + ((49520162200,21594696044109588) + ((36385944321,21971420721860477) + ((23522169230,21958786629312000) + ((4336605193,6442415609503839) + ((0,0) : ℕ × ℕ))))))))))))))) = (1128108452954,322447420179896000) := by decide +kernel

theorem completeRung2000000_composite_certificate :
    compositeSieveTotals 1000000000000 2000000 (coprimeWheelPrimes 2000000) 1 1 = (1128108452954,322447420179896000) := by
  have h0 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 0) 1 1 =
      (211149499684,46368795452616726) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 1) 1 1 =
      (156492141335,34994465817893187) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 2) 1 1 =
      (105644175917,24201767793240626) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 3) 1 1 =
      (86457538106,20205727389316789) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 4) 1 1 =
      (65284198088,15661001186529813) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 5) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 5) 1 1 =
      (89825985754,22404383324710982) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 7) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 7) 1 1 =
      (87523627175,22956035401756051) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 10) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 10) 1 1 =
      (74145148021,20468114352621707) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 14) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk7
  have h8 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 14) 1 1 =
      (75329887897,22163681204407222) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 21) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk8
  have h9 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 21) 1 1 =
      (62491370033,21056129252016993) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 32) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk9
  have h10 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 32) 1 1 =
      (49520162200,21594696044109588) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 50) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk10
  have h11 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 50) 1 1 =
      (36385944321,21971420721860477) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 81) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk11
  have h12 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 81) 1 1 =
      (23522169230,21958786629312000) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 147) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk12
  have h13 : compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 147) 1 1 =
      (4336605193,6442415609503839) + compositeSieveTotals 1000000000000 2000000 ((coprimeWheelPrimes 2000000).drop 219) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2000000) (by decide)
      completeRung2000000_composite_chunk13
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 (sieveTotals_step h8 (sieveTotals_step h9 (sieveTotals_step h10 (sieveTotals_step h11 (sieveTotals_step h12 (sieveTotals_step h13 completeRung2000000_composite_tail)))))))))))))).trans completeRung2000000_composite_arithmetic)

theorem completeRung2000000_fast_totals_certificate :
    fastSieveTotals 1000000000000 2000000 (coprimeWheelPrimes 2000000) 1 1=(3920890840407,471381005744894307) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 2000000) (by decide)
    completeRung2000000_prime_summary.1 completeRung2000000_composite_certificate (by decide +kernel)

theorem completeRung2000000_prime_count_certificate :
    (coprimeBasePrimes 2000000).length=148933 := completeRung2000000_prime_summary.2

theorem completeRung2000000_raw_certificate :
    fastSieveTotals 1000000000000 2000000 (coprimeWheelPrimes 2000000) 1 1=(3920890840407,471381005744894307) ∧
      (coprimeBasePrimes 2000000).length=148933 :=
  ⟨completeRung2000000_fast_totals_certificate,completeRung2000000_prime_count_certificate⟩

end BrunTitchmarsh
