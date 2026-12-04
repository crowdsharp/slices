import BrunTitchmarsh.CompleteRungChunks1000000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung1000000_composite_arithmetic : ((196739623386,23176467939614098) + ((145413791960,17495596943306267) + ((177706672105,22216149252984294) + ((172716118335,23296820696375293) + ((150919659787,22702087138483650) + ((109986370611,22016013576322173) + ((59446602583,22147955887019434) + ((5707175098,4136748160769634) + ((0,0) : ℕ × ℕ))))))))) = (1018636013865,157187839594874843) := by decide +kernel

theorem completeRung1000000_composite_certificate :
    compositeSieveTotals 1000000000000 1000000 (coprimeWheelPrimes 1000000) 1 1 = (1018636013865,157187839594874843) := by
  have h0 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 0) 1 1 =
      (196739623386,23176467939614098) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 1) 1 1 =
      (145413791960,17495596943306267) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 2) 1 1 =
      (177706672105,22216149252984294) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 4) 1 1 =
      (172716118335,23296820696375293) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 8) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 8) 1 1 =
      (150919659787,22702087138483650) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 17) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 17) 1 1 =
      (109986370611,22016013576322173) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 39) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 39) 1 1 =
      (59446602583,22147955887019434) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 105) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 105) 1 1 =
      (5707175098,4136748160769634) + compositeSieveTotals 1000000000000 1000000 ((coprimeWheelPrimes 1000000).drop 164) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1000000) (by decide)
      completeRung1000000_composite_chunk7
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 completeRung1000000_composite_tail)))))))).trans completeRung1000000_composite_arithmetic)

theorem completeRung1000000_fast_totals_certificate :
    fastSieveTotals 1000000000000 1000000 (coprimeWheelPrimes 1000000) 1 1=(3762454008985,235686327230982713) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 1000000) (by decide)
    completeRung1000000_prime_summary.1 completeRung1000000_composite_certificate (by decide +kernel)

theorem completeRung1000000_prime_count_certificate :
    (coprimeBasePrimes 1000000).length=78498 := completeRung1000000_prime_summary.2

theorem completeRung1000000_raw_certificate :
    fastSieveTotals 1000000000000 1000000 (coprimeWheelPrimes 1000000) 1 1=(3762454008985,235686327230982713) ∧
      (coprimeBasePrimes 1000000).length=78498 :=
  ⟨completeRung1000000_fast_totals_certificate,completeRung1000000_prime_count_certificate⟩

end BrunTitchmarsh
