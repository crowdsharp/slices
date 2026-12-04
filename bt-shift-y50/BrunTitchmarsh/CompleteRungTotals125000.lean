import BrunTitchmarsh.CompleteRungChunks125000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung125000_composite_arithmetic : ((706293402109,17728892381641565) + ((0,0) : ℕ × ℕ)) = (706293402109,17728892381641565) := by decide +kernel

theorem completeRung125000_composite_certificate :
    compositeSieveTotals 1000000000000 125000 (coprimeWheelPrimes 125000) 1 1 = (706293402109,17728892381641565) := by
  have h0 : compositeSieveTotals 1000000000000 125000 ((coprimeWheelPrimes 125000).drop 0) 1 1 =
      (706293402109,17728892381641565) + compositeSieveTotals 1000000000000 125000 ((coprimeWheelPrimes 125000).drop 67) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 125000) (by decide)
      completeRung125000_composite_chunk0
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 completeRung125000_composite_tail).trans completeRung125000_composite_arithmetic)

theorem completeRung125000_fast_totals_certificate :
    fastSieveTotals 1000000000000 125000 (coprimeWheelPrimes 125000) 1 1=(3287172191683,29463054139238225) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 125000) (by decide)
    completeRung125000_prime_summary.1 completeRung125000_composite_certificate (by decide +kernel)

theorem completeRung125000_prime_count_certificate :
    (coprimeBasePrimes 125000).length=11734 := completeRung125000_prime_summary.2

theorem completeRung125000_raw_certificate :
    fastSieveTotals 1000000000000 125000 (coprimeWheelPrimes 125000) 1 1=(3287172191683,29463054139238225) ∧
      (coprimeBasePrimes 125000).length=11734 :=
  ⟨completeRung125000_fast_totals_certificate,completeRung125000_prime_count_certificate⟩

end BrunTitchmarsh
