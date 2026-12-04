import BrunTitchmarsh.CompleteRungChunks1600000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung1600000_composite_arithmetic : ((206510346940,37090585041295263) + ((152926958745,27997525354046921) + ((103129481014,19364802669373306) + ((84339572220,16168712496153791) + ((110010399725,21964264613429060) + ((100817631899,21300127590860663) + ((97123964479,21844018463604807) + ((87070824016,21438793109651754) + ((71745855113,22308592516705568) + ((48146896538,21858403496310731) + ((28831362175,22063316962671651) + ((1967538773,2578055265582523) + ((0,0) : ℕ × ℕ))))))))))))) = (1092620831637,255977197579686038) := by decide +kernel

theorem completeRung1600000_composite_certificate :
    compositeSieveTotals 1000000000000 1600000 (coprimeWheelPrimes 1600000) 1 1 = (1092620831637,255977197579686038) := by
  have h0 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 0) 1 1 =
      (206510346940,37090585041295263) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 1) 1 1 =
      (152926958745,27997525354046921) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 2) 1 1 =
      (103129481014,19364802669373306) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 3) 1 1 =
      (84339572220,16168712496153791) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 4) 1 1 =
      (110010399725,21964264613429060) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 6) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 6) 1 1 =
      (100817631899,21300127590860663) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 9) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 9) 1 1 =
      (97123964479,21844018463604807) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 14) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 14) 1 1 =
      (87070824016,21438793109651754) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 23) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk7
  have h8 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 23) 1 1 =
      (71745855113,22308592516705568) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 40) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk8
  have h9 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 40) 1 1 =
      (48146896538,21858403496310731) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 71) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk9
  have h10 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 71) 1 1 =
      (28831362175,22063316962671651) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 153) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk10
  have h11 : compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 153) 1 1 =
      (1967538773,2578055265582523) + compositeSieveTotals 1000000000000 1600000 ((coprimeWheelPrimes 1600000).drop 201) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1600000) (by decide)
      completeRung1600000_composite_chunk11
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 (sieveTotals_step h8 (sieveTotals_step h9 (sieveTotals_step h10 (sieveTotals_step h11 completeRung1600000_composite_tail)))))))))))).trans completeRung1600000_composite_arithmetic)

theorem completeRung1600000_fast_totals_certificate :
    fastSieveTotals 1000000000000 1600000 (coprimeWheelPrimes 1600000) 1 1=(3869886486577,377104752111177593) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 1600000) (by decide)
    completeRung1600000_prime_summary.1 completeRung1600000_composite_certificate (by decide +kernel)

theorem completeRung1600000_prime_count_certificate :
    (coprimeBasePrimes 1600000).length=121127 := completeRung1600000_prime_summary.2

theorem completeRung1600000_raw_certificate :
    fastSieveTotals 1000000000000 1600000 (coprimeWheelPrimes 1600000) 1 1=(3869886486577,377104752111177593) ∧
      (coprimeBasePrimes 1600000).length=121127 :=
  ⟨completeRung1600000_fast_totals_certificate,completeRung1600000_prime_count_certificate⟩

end BrunTitchmarsh
