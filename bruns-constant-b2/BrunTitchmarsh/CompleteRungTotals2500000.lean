import BrunTitchmarsh.CompleteRungChunks2500000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung2500000_composite_arithmetic : ((215784547651,57955931560415862) + ((160060815933,43749630695019852) + ((108160233956,30249196897965983) + ((88578404832,25259951610569221) + ((66940860384,19565927621174680) + ((48901133709,14716832069808183) + ((43318034019,13265378309161881) + ((63267290790,20060474060471518) + ((70016723833,23024294662120113) + ((60153986761,20742257743569362) + ((58515937422,21240940417955906) + ((52643075976,21146849633060549) + ((45164119502,22185748177270456) + ((35240326682,22164345495597208) + ((25652397048,21697841951704618) + ((17627418917,21894075498152818) + ((3841154934,7221323275692898) + ((0,0) : ℕ × ℕ)))))))))))))))))) = (1163866462349,406140999679711108) := by decide +kernel

theorem completeRung2500000_composite_certificate :
    compositeSieveTotals 1000000000000 2500000 (coprimeWheelPrimes 2500000) 1 1 = (1163866462349,406140999679711108) := by
  have h0 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 0) 1 1 =
      (215784547651,57955931560415862) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 1) 1 1 =
      (160060815933,43749630695019852) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 2) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 2) 1 1 =
      (108160233956,30249196897965983) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 3) 1 1 =
      (88578404832,25259951610569221) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 4) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 4) 1 1 =
      (66940860384,19565927621174680) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 5) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 5) 1 1 =
      (48901133709,14716832069808183) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 6) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk5
  have h6 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 6) 1 1 =
      (43318034019,13265378309161881) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 7) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk6
  have h7 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 7) 1 1 =
      (63267290790,20060474060471518) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 9) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk7
  have h8 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 9) 1 1 =
      (70016723833,23024294662120113) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 12) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk8
  have h9 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 12) 1 1 =
      (60153986761,20742257743569362) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 16) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk9
  have h10 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 16) 1 1 =
      (58515937422,21240940417955906) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 22) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk10
  have h11 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 22) 1 1 =
      (52643075976,21146849633060549) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 31) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk11
  have h12 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 31) 1 1 =
      (45164119502,22185748177270456) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 45) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk12
  have h13 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 45) 1 1 =
      (35240326682,22164345495597208) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 66) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk13
  have h14 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 66) 1 1 =
      (25652397048,21697841951704618) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 99) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk14
  have h15 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 99) 1 1 =
      (17627418917,21894075498152818) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 165) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk15
  have h16 : compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 165) 1 1 =
      (3841154934,7221323275692898) + compositeSieveTotals 1000000000000 2500000 ((coprimeWheelPrimes 2500000).drop 245) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 2500000) (by decide)
      completeRung2500000_composite_chunk16
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 (sieveTotals_step h6 (sieveTotals_step h7 (sieveTotals_step h8 (sieveTotals_step h9 (sieveTotals_step h10 (sieveTotals_step h11 (sieveTotals_step h12 (sieveTotals_step h13 (sieveTotals_step h14 (sieveTotals_step h15 (sieveTotals_step h16 completeRung2500000_composite_tail))))))))))))))))).trans completeRung2500000_composite_arithmetic)

theorem completeRung2500000_fast_totals_certificate :
    fastSieveTotals 1000000000000 2500000 (coprimeWheelPrimes 2500000) 1 1=(3971890462284,589213615727985603) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 2500000) (by decide)
    completeRung2500000_prime_summary.1 completeRung2500000_composite_certificate (by decide +kernel)

theorem completeRung2500000_prime_count_certificate :
    (coprimeBasePrimes 2500000).length=183072 := completeRung2500000_prime_summary.2

theorem completeRung2500000_raw_certificate :
    fastSieveTotals 1000000000000 2500000 (coprimeWheelPrimes 2500000) 1 1=(3971890462284,589213615727985603) ∧
      (coprimeBasePrimes 2500000).length=183072 :=
  ⟨completeRung2500000_fast_totals_certificate,completeRung2500000_prime_count_certificate⟩

end BrunTitchmarsh
