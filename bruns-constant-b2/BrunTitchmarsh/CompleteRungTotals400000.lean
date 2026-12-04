import BrunTitchmarsh.CompleteRungChunks400000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung400000_composite_arithmetic : ((467153129134,25171450757664964) + ((332600943373,22868631997211540) + ((77972996627,12374761969604679) + ((0,0) : ℕ × ℕ)))) = (877727069134,60414844724481183) := by decide +kernel

theorem completeRung400000_composite_certificate :
    compositeSieveTotals 1000000000000 400000 (coprimeWheelPrimes 400000) 1 1 = (877727069134,60414844724481183) := by
  have h0 : compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 0) 1 1 =
      (467153129134,25171450757664964) + compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 400000) (by decide)
      completeRung400000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 4) 1 1 =
      (332600943373,22868631997211540) + compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 25) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 400000) (by decide)
      completeRung400000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 25) 1 1 =
      (77972996627,12374761969604679) + compositeSieveTotals 1000000000000 400000 ((coprimeWheelPrimes 400000).drop 111) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 400000) (by decide)
      completeRung400000_composite_chunk2
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 completeRung400000_composite_tail))).trans completeRung400000_composite_arithmetic)

theorem completeRung400000_fast_totals_certificate :
    fastSieveTotals 1000000000000 400000 (coprimeWheelPrimes 400000) 1 1=(3553017156681,94275195304706976) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 400000) (by decide)
    completeRung400000_prime_summary.1 completeRung400000_composite_certificate (by decide +kernel)

theorem completeRung400000_prime_count_certificate :
    (coprimeBasePrimes 400000).length=33860 := completeRung400000_prime_summary.2

theorem completeRung400000_raw_certificate :
    fastSieveTotals 1000000000000 400000 (coprimeWheelPrimes 400000) 1 1=(3553017156681,94275195304706976) ∧
      (coprimeBasePrimes 400000).length=33860 :=
  ⟨completeRung400000_fast_totals_certificate,completeRung400000_prime_count_certificate⟩

end BrunTitchmarsh
