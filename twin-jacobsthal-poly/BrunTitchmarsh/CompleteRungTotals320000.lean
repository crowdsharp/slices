import BrunTitchmarsh.CompleteRungChunks320000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung320000_composite_arithmetic : ((543193207066,24515433483707767) + ((298726786356,22701959822523477) + ((2253529346,595653299250406) + ((0,0) : ℕ × ℕ)))) = (844173522768,47813046605481650) := by decide +kernel

theorem completeRung320000_composite_certificate :
    compositeSieveTotals 1000000000000 320000 (coprimeWheelPrimes 320000) 1 1 = (844173522768,47813046605481650) := by
  have h0 : compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 0) 1 1 =
      (543193207066,24515433483707767) + compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 6) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 320000) (by decide)
      completeRung320000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 6) 1 1 =
      (298726786356,22701959822523477) + compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 77) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 320000) (by decide)
      completeRung320000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 77) 1 1 =
      (2253529346,595653299250406) + compositeSieveTotals 1000000000000 320000 ((coprimeWheelPrimes 320000).drop 99) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 320000) (by decide)
      completeRung320000_composite_chunk2
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 completeRung320000_composite_tail))).trans completeRung320000_composite_arithmetic)

theorem completeRung320000_fast_totals_certificate :
    fastSieveTotals 1000000000000 320000 (coprimeWheelPrimes 320000) 1 1=(3502018334595,75421362295146611) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 320000) (by decide)
    completeRung320000_prime_summary.1 completeRung320000_composite_certificate (by decide +kernel)

theorem completeRung320000_prime_count_certificate :
    (coprimeBasePrimes 320000).length=27608 := completeRung320000_prime_summary.2

theorem completeRung320000_raw_certificate :
    fastSieveTotals 1000000000000 320000 (coprimeWheelPrimes 320000) 1 1=(3502018334595,75421362295146611) ∧
      (coprimeBasePrimes 320000).length=27608 :=
  ⟨completeRung320000_fast_totals_certificate,completeRung320000_prime_count_certificate⟩

end BrunTitchmarsh
