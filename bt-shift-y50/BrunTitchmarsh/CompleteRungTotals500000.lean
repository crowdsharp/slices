import BrunTitchmarsh.CompleteRungChunks500000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung500000_composite_arithmetic : ((406694959163,26394775993278438) + ((309362295311,23003266321991599) + ((181200494494,22405881393840034) + ((14348604896,4505335075181127) + ((0,0) : ℕ × ℕ))))) = (911606353864,76309258784291198) := by decide +kernel

theorem completeRung500000_composite_certificate :
    compositeSieveTotals 1000000000000 500000 (coprimeWheelPrimes 500000) 1 1 = (911606353864,76309258784291198) := by
  have h0 : compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 0) 1 1 =
      (406694959163,26394775993278438) + compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 500000) (by decide)
      completeRung500000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 3) 1 1 =
      (309362295311,23003266321991599) + compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 12) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 500000) (by decide)
      completeRung500000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 12) 1 1 =
      (181200494494,22405881393840034) + compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 62) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 500000) (by decide)
      completeRung500000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 62) 1 1 =
      (14348604896,4505335075181127) + compositeSieveTotals 1000000000000 500000 ((coprimeWheelPrimes 500000).drop 122) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 500000) (by decide)
      completeRung500000_composite_chunk3
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 completeRung500000_composite_tail)))).trans completeRung500000_composite_arithmetic)

theorem completeRung500000_fast_totals_certificate :
    fastSieveTotals 1000000000000 500000 (coprimeWheelPrimes 500000) 1 1=(3604028085366,117847643627816402) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 500000) (by decide)
    completeRung500000_prime_summary.1 completeRung500000_composite_certificate (by decide +kernel)

theorem completeRung500000_prime_count_certificate :
    (coprimeBasePrimes 500000).length=41538 := completeRung500000_prime_summary.2

theorem completeRung500000_raw_certificate :
    fastSieveTotals 1000000000000 500000 (coprimeWheelPrimes 500000) 1 1=(3604028085366,117847643627816402) ∧
      (coprimeBasePrimes 500000).length=41538 :=
  ⟨completeRung500000_fast_totals_certificate,completeRung500000_prime_count_certificate⟩

end BrunTitchmarsh
