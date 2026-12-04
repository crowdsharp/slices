import BrunTitchmarsh.CompleteRungChunks250000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung250000_composite_arithmetic : ((663944104430,25216115433451900) + ((143412622978,11660042452322385) + ((0,0) : ℕ × ℕ))) = (807356727408,36876157885774285) := by decide +kernel

theorem completeRung250000_composite_certificate :
    compositeSieveTotals 1000000000000 250000 (coprimeWheelPrimes 250000) 1 1 = (807356727408,36876157885774285) := by
  have h0 : compositeSieveTotals 1000000000000 250000 ((coprimeWheelPrimes 250000).drop 0) 1 1 =
      (663944104430,25216115433451900) + compositeSieveTotals 1000000000000 250000 ((coprimeWheelPrimes 250000).drop 13) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 250000) (by decide)
      completeRung250000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 250000 ((coprimeWheelPrimes 250000).drop 13) 1 1 =
      (143412622978,11660042452322385) + compositeSieveTotals 1000000000000 250000 ((coprimeWheelPrimes 250000).drop 91) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 250000) (by decide)
      completeRung250000_composite_chunk1
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 completeRung250000_composite_tail)).trans completeRung250000_composite_arithmetic)

theorem completeRung250000_fast_totals_certificate :
    fastSieveTotals 1000000000000 250000 (coprimeWheelPrimes 250000) 1 1=(3445581428172,58920434335208796) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 250000) (by decide)
    completeRung250000_prime_summary.1 completeRung250000_composite_certificate (by decide +kernel)

theorem completeRung250000_prime_count_certificate :
    (coprimeBasePrimes 250000).length=22044 := completeRung250000_prime_summary.2

theorem completeRung250000_raw_certificate :
    fastSieveTotals 1000000000000 250000 (coprimeWheelPrimes 250000) 1 1=(3445581428172,58920434335208796) ∧
      (coprimeBasePrimes 250000).length=22044 :=
  ⟨completeRung250000_fast_totals_certificate,completeRung250000_prime_count_certificate⟩

end BrunTitchmarsh
