import BrunTitchmarsh.WheelBlockScan
import BrunTitchmarsh.SmallLengthCertificates

/-! Generated integer witnesses for ceiling indices 51 through 200.
The rolling wheel checks, small-prime counts, and rational inequalities
are each proved in Lean; the generator is not a proof oracle. -/
namespace BrunTitchmarsh

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def moderateGlobalCounts210 : List ℕ := [15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47]

theorem moderateWheel210_scan : ∀ i : Fin 150,
    wheelBlockScan 210 (i.val + 51) moderateGlobalCounts210[i.val]!
      210 0 (prefixCount 210 (i.val + 51)) = true := by decide

theorem moderateSmallPrime_counts : ∀ i : Fin 150,
    smallPrimeEnvelope 7 (i.val + 51) ≤ moderateGlobalCounts210[i.val]! := by decide

theorem moderateEnvelope210_bound (i : Fin 150) :
    globalPrimeEnvelope 210 7 (i.val + 51) ≤ moderateGlobalCounts210[i.val]! := by
  exact max_le (upperEnvelope_le_of_scan (moderateWheel210_scan i)) (moderateSmallPrime_counts i)

theorem moderateWheel210_numeric : ∀ i : Fin 150,
    0 < moderateGlobalCounts210[i.val]! ∧
    moderateGlobalCounts210[i.val]! ≤ 2 * (i.val + 50) ∧
    (969 / 400 : ℚ) ≤ 2 * (i.val + 50 : ℕ) / moderateGlobalCounts210[i.val]! -
      smallLogUpper (i.val + 50) := by
  intro i
  fin_cases i <;> norm_num [moderateGlobalCounts210, smallLogUpper,
    certificateLogExponent, logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ]

end BrunTitchmarsh
