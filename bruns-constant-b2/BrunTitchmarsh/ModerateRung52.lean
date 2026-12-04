import BrunTitchmarsh.BridgeRungCertificates

/-! A small certified sieve level for the remaining transition window. -/
namespace BrunTitchmarsh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem moderate52_integer_certificate :
    enumerationJLower 1000000000000 52 (bridgePrimes 52) = 1514217485409 ∧
    enumerationUpsilonUpper 1000000000000 52 (bridgePrimes 52) = 13028434970831 := by
  rw [← rowJLower_eq (bridgePrimes_covers (by norm_num : 52 ≤ 220)).prime (bridgePrimes_sorted 52),
    ← rowUpsilonUpper_eq (bridgePrimes_covers (by norm_num : 52 ≤ 220)).prime (bridgePrimes_sorted 52)]
  decide

theorem primeCounting_rung52_far {x y : ℝ} (hx : 52 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1514217485409 * y +
      rungError 1514217485409 13028434970831 0 := by
  have h := primeCounting_from_enumeration (bridgePrimes_covers (by norm_num : 52 ≤ 220))
    (bridgePrimes_sorted 52) (by norm_num : 0 < 1000000000000)
    (by norm_num : 0 < 1514217485409)
    (le_of_eq moderate52_integer_certificate.1.symm)
    (le_of_eq moderate52_integer_certificate.2) (by norm_num : 7 ≤ 52) hx hy
  convert h using 1
  unfold rungSlope rungError
  ring

end BrunTitchmarsh
