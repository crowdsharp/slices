import BrunTitchmarsh.CompleteRungChunks200000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung200000_composite_arithmetic : ((729098034021,24714611573185191) + ((45389801765,4439958738141278) + ((0,0) : ℕ × ℕ))) = (774487835786,29154570311326469) := by decide +kernel

theorem completeRung200000_composite_certificate :
    compositeSieveTotals 1000000000000 200000 (coprimeWheelPrimes 200000) 1 1 = (774487835786,29154570311326469) := by
  have h0 : compositeSieveTotals 1000000000000 200000 ((coprimeWheelPrimes 200000).drop 0) 1 1 =
      (729098034021,24714611573185191) + compositeSieveTotals 1000000000000 200000 ((coprimeWheelPrimes 200000).drop 27) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 200000) (by decide)
      completeRung200000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 200000 ((coprimeWheelPrimes 200000).drop 27) 1 1 =
      (45389801765,4439958738141278) + compositeSieveTotals 1000000000000 200000 ((coprimeWheelPrimes 200000).drop 82) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 200000) (by decide)
      completeRung200000_composite_chunk1
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 completeRung200000_composite_tail)).trans completeRung200000_composite_arithmetic)

theorem completeRung200000_fast_totals_certificate :
    fastSieveTotals 1000000000000 200000 (coprimeWheelPrimes 200000) 1 1=(3394591581517,47138810518844820) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 200000) (by decide)
    completeRung200000_prime_summary.1 completeRung200000_composite_certificate (by decide +kernel)

theorem completeRung200000_prime_count_certificate :
    (coprimeBasePrimes 200000).length=17984 := completeRung200000_prime_summary.2

theorem completeRung200000_raw_certificate :
    fastSieveTotals 1000000000000 200000 (coprimeWheelPrimes 200000) 1 1=(3394591581517,47138810518844820) ∧
      (coprimeBasePrimes 200000).length=17984 :=
  ⟨completeRung200000_fast_totals_certificate,completeRung200000_prime_count_certificate⟩

end BrunTitchmarsh
