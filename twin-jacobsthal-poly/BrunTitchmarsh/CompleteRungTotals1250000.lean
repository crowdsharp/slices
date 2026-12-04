import BrunTitchmarsh.CompleteRungChunks1250000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung1250000_composite_arithmetic : ((201381756116,28979044764879133) + ((148980189840,21870039510938503) + ((100341013045,15123445792654623) + ((143790943197,22437803372875829) + ((115924439104,19340672447779510) + ((120473881077,21641036637718696) + ((106974669199,22122745180894092) + ((72085372840,21786045812293288) + ((40825645155,22055220032027612) + ((2811147527,2778261287232329) + ((0,0) : ℕ × ℕ))))))))))) = (1053589057100,198134314839293615) := by decide +kernel

theorem completeRung1250000_composite_certificate :
    compositeSieveTotals 1000000000000 1250000 (coprimeWheelPrimes 1250000) 1 1 = (1053589057100,198134314839293615) := by
  have h0 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 0) 1 1 =
      (201381756116,28979044764879133) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 1) 1 1 =
      (148980189840,21870039510938503) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 2) 1 1 =
      (100341013045,15123445792654623) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 3) 1 1 =
      (143790943197,22437803372875829) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 5) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 5) 1 1 =
      (115924439104,19340672447779510) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 8) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 8) 1 1 =
      (120473881077,21641036637718696) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 14) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 14) 1 1 =
      (106974669199,22122745180894092) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 27) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 27) 1 1 =
      (72085372840,21786045812293288) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 54) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk7
  have h8 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 54) 1 1 =
      (40825645155,22055220032027612) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 131) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk8
  have h9 : compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 131) 1 1 =
      (2811147527,2778261287232329) + compositeSieveTotals 1000000000000 1250000 ((coprimeWheelPrimes 1250000).drop 183) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 1250000) (by decide)
      completeRung1250000_composite_chunk9
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 (sieveTotals_step h8 (sieveTotals_step h9 completeRung1250000_composite_tail)))))))))).trans completeRung1250000_composite_arithmetic)

theorem completeRung1250000_fast_totals_certificate :
    fastSieveTotals 1000000000000 1250000 (coprimeWheelPrimes 1250000) 1 1=(3813454118078,294603834569560242) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 1250000) (by decide)
    completeRung1250000_prime_summary.1 completeRung1250000_composite_certificate (by decide +kernel)

theorem completeRung1250000_prime_count_certificate :
    (coprimeBasePrimes 1250000).length=96469 := completeRung1250000_prime_summary.2

theorem completeRung1250000_raw_certificate :
    fastSieveTotals 1000000000000 1250000 (coprimeWheelPrimes 1250000) 1 1=(3813454118078,294603834569560242) ∧
      (coprimeBasePrimes 1250000).length=96469 :=
  ⟨completeRung1250000_fast_totals_certificate,completeRung1250000_prime_count_certificate⟩

end BrunTitchmarsh
