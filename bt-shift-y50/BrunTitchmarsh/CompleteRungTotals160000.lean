import BrunTitchmarsh.CompleteRungChunks160000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung160000_composite_arithmetic : ((741888855899,23026798440030138) + ((0,0) : ℕ × ℕ)) = (741888855899,23026798440030138) := by decide +kernel

theorem completeRung160000_composite_certificate :
    compositeSieveTotals 1000000000000 160000 (coprimeWheelPrimes 160000) 1 1 = (741888855899,23026798440030138) := by
  have h0 : compositeSieveTotals 1000000000000 160000 ((coprimeWheelPrimes 160000).drop 0) 1 1 =
      (741888855899,23026798440030138) + compositeSieveTotals 1000000000000 160000 ((coprimeWheelPrimes 160000).drop 74) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 160000) (by decide)
      completeRung160000_composite_chunk0
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 completeRung160000_composite_tail).trans completeRung160000_composite_arithmetic)

theorem completeRung160000_fast_totals_certificate :
    fastSieveTotals 1000000000000 160000 (coprimeWheelPrimes 160000) 1 1=(3343578929198,37710001820198689) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 160000) (by decide)
    completeRung160000_prime_summary.1 completeRung160000_composite_certificate (by decide +kernel)

theorem completeRung160000_prime_count_certificate :
    (coprimeBasePrimes 160000).length=14683 := completeRung160000_prime_summary.2

theorem completeRung160000_raw_certificate :
    fastSieveTotals 1000000000000 160000 (coprimeWheelPrimes 160000) 1 1=(3343578929198,37710001820198689) ∧
      (coprimeBasePrimes 160000).length=14683 :=
  ⟨completeRung160000_fast_totals_certificate,completeRung160000_prime_count_certificate⟩

end BrunTitchmarsh
