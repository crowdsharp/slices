import BrunTitchmarsh.CompleteRungChunks800000
import BrunTitchmarsh.CompletePrimeSummaries
import BrunTitchmarsh.SieveChunkAssembly

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] compositeSieveChunk compositeSieveTotals fastSieveTotals primeTailTotals List.filter List.takeWhile coprimeWheelPrimes coprimeBasePrimes

theorem completeRung800000_composite_arithmetic : ((192104851891,18542851405064675) + ((237154603442,23675899702805084) + ((216180104441,23321510444898452) + ((184447881393,22790421179552262) + ((118057401952,22127078448787240) + ((35924862129,14138918768066428) + ((0,0) : ℕ × ℕ))))))) = (983869705248,124596679949174141) := by decide +kernel

theorem completeRung800000_composite_certificate :
    compositeSieveTotals 1000000000000 800000 (coprimeWheelPrimes 800000) 1 1 = (983869705248,124596679949174141) := by
  have h0 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 0) 1 1 =
      (192104851891,18542851405064675) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 1) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk0
  have h1 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 1) 1 1 =
      (237154603442,23675899702805084) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 3) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk1
  have h2 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 3) 1 1 =
      (216180104441,23321510444898452) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 7) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk2
  have h3 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 7) 1 1 =
      (184447881393,22790421179552262) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 18) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk3
  have h4 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 18) 1 1 =
      (118057401952,22127078448787240) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 51) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk4
  have h5 : compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 51) 1 1 =
      (35924862129,14138918768066428) + compositeSieveTotals 1000000000000 800000 ((coprimeWheelPrimes 800000).drop 150) 1 1 := by
    exact compositeSieveTotals_link (coprimeWheelPrimes_sorted 800000) (by decide)
      completeRung800000_composite_chunk5
  exact compositeSieveTotals_of_drop_zero ((sieveTotals_step h0 (sieveTotals_step h1 (sieveTotals_step h2 (sieveTotals_step h3 (sieveTotals_step h4 (sieveTotals_step h5 completeRung800000_composite_tail)))))).trans completeRung800000_composite_arithmetic)

theorem completeRung800000_fast_totals_certificate :
    fastSieveTotals 1000000000000 800000 (coprimeWheelPrimes 800000) 1 1=(3711448057584,188548135105974616) := by
  exact fastSieveTotals_of_split_certificate (coprimeWheelPrimes_sorted 800000) (by decide)
    completeRung800000_prime_summary.1 completeRung800000_composite_certificate (by decide +kernel)

theorem completeRung800000_prime_count_certificate :
    (coprimeBasePrimes 800000).length=63951 := completeRung800000_prime_summary.2

theorem completeRung800000_raw_certificate :
    fastSieveTotals 1000000000000 800000 (coprimeWheelPrimes 800000) 1 1=(3711448057584,188548135105974616) ∧
      (coprimeBasePrimes 800000).length=63951 :=
  ⟨completeRung800000_fast_totals_certificate,completeRung800000_prime_count_certificate⟩

end BrunTitchmarsh
