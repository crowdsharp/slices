import BrunTitchmarsh.CompleteRungChunks650000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung650000_composite_arithmetic : ((326326622033,26441874919602955) + ((266963967062,23375758757060733) + ((223324430078,22927168082657572) + ((122175921718,22251313575098955) + ((13025790795,5376657050793417) + ((0,0) : ℕ × ℕ)))))) = (951816731686,100372772385213632) := by decide +kernel

theorem completeRung650000_composite_certificate :
    compositeSieveTotals 1000000000000 650000 (coprimeWheelPrimes 650000) 1 1 = (951816731686,100372772385213632) := by
  have h0 : compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 0) 1 1 =
      (326326622033,26441874919602955) + compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 650000) (by decide)
      completeRung650000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 2) 1 1 =
      (266963967062,23375758757060733) + compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 6) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 650000) (by decide)
      completeRung650000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 6) 1 1 =
      (223324430078,22927168082657572) + compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 19) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 650000) (by decide)
      completeRung650000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 19) 1 1 =
      (122175921718,22251313575098955) + compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 71) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 650000) (by decide)
      completeRung650000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 71) 1 1 =
      (13025790795,5376657050793417) + compositeSieveTotals 1000000000000 650000 ((coprimeWheelPrimes 650000).drop 135) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 650000) (by decide)
      completeRung650000_composite_chunk4
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 completeRung650000_composite_tail))))).trans completeRung650000_composite_arithmetic)

theorem completeRung650000_fast_totals_certificate :
    fastSieveTotals 1000000000000 650000 (coprimeWheelPrimes 650000) 1 1=(3664000132872,153204196752095130) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 650000) (by decide)
    completeRung650000_prime_summary.1 completeRung650000_composite_certificate (by decide +kernel)

theorem completeRung650000_prime_count_certificate :
    (coprimeBasePrimes 650000).length=52831 := completeRung650000_prime_summary.2

theorem completeRung650000_raw_certificate :
    fastSieveTotals 1000000000000 650000 (coprimeWheelPrimes 650000) 1 1=(3664000132872,153204196752095130) ∧
      (coprimeBasePrimes 650000).length=52831 :=
  ⟨completeRung650000_fast_totals_certificate,completeRung650000_prime_count_certificate⟩

end BrunTitchmarsh
