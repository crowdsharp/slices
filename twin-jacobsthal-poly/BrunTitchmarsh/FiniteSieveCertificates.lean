import BrunTitchmarsh.EnumerationRows

/-! Small kernel-evaluated instances of the proved finite enumeration.
These certificates do not claim the full 5,000,000 cutoff or the whole bridge. -/
namespace BrunTitchmarsh

def sievePrimes70 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def sievePrimes220 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

theorem sievePrimes70_sorted : sievePrimes70.Pairwise (· < ·) := by decide

theorem sievePrimes220_sorted : sievePrimes220.Pairwise (· < ·) := by decide

set_option maxRecDepth 4096 in
theorem sievePrimes70_covers : PrimeListCovers 210 70 sievePrimes70 := by
  apply primeListCovers_of_finite_check
  decide

set_option maxRecDepth 4096 in
theorem sievePrimes220_covers : PrimeListCovers 210 220 sievePrimes220 := by
  apply primeListCovers_of_finite_check
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem sieve70_integer_totals :
    enumerationJLower 1000000000000 70 sievePrimes70 = 1582507815766 ∧
    enumerationUpsilonUpper 1000000000000 70 sievePrimes70 = 17165015631552 ∧
    (prunedProducts 70 sievePrimes70).length = 16 := by
  rw [← rowJLower_eq sievePrimes70_covers.prime sievePrimes70_sorted,
    ← rowUpsilonUpper_eq sievePrimes70_covers.prime sievePrimes70_sorted]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem sieve220_integer_totals :
    enumerationJLower 1000000000000 220 sievePrimes220 = 1829675137909 ∧
    enumerationUpsilonUpper 1000000000000 220 sievePrimes220 = 49702405831439 ∧
    (prunedProducts 220 sievePrimes220).length = 47 := by
  rw [← rowJLower_eq sievePrimes220_covers.prime sievePrimes220_sorted,
    ← rowUpsilonUpper_eq sievePrimes220_covers.prime sievePrimes220_sorted]
  decide

theorem sieve70_certified_enclosures :
    (1582507815766 / 1000000000000 : ℝ) ≤ jSum 210 70 ∧
    upsilonSum 210 70 ≤ (17165015631552 / 1000000000000 : ℝ) := by
  constructor
  · simpa only [sieve70_integer_totals.1, Nat.cast_ofNat] using
      enumerationJLower_real_cutoff (S := 1000000000000)
        sievePrimes70_covers sievePrimes70_sorted (by norm_num)
  · simpa only [sieve70_integer_totals.2.1, Nat.cast_ofNat] using
      enumerationUpsilonUpper_real_cutoff (S := 1000000000000)
        sievePrimes70_covers sievePrimes70_sorted (by norm_num)

theorem sieve220_certified_enclosures :
    (1829675137909 / 1000000000000 : ℝ) ≤ jSum 210 220 ∧
    upsilonSum 210 220 ≤ (49702405831439 / 1000000000000 : ℝ) := by
  constructor
  · simpa only [sieve220_integer_totals.1, Nat.cast_ofNat] using
      enumerationJLower_real_cutoff (S := 1000000000000)
        sievePrimes220_covers sievePrimes220_sorted (by norm_num)
  · simpa only [sieve220_integer_totals.2.1, Nat.cast_ofNat] using
      enumerationUpsilonUpper_real_cutoff (S := 1000000000000)
        sievePrimes220_covers sievePrimes220_sorted (by norm_num)

theorem primeCounting_sieve70 {x y : ℝ} (hx : 70 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (8 / 35 : ℝ) * 1000000000000 * y / 1582507815766 +
      (106 / 35 : ℝ) * (17165015631552 / 1582507815766)^2 := by
  exact primeCounting_from_enumeration sievePrimes70_covers sievePrimes70_sorted
    (by norm_num) (by norm_num) (le_of_eq sieve70_integer_totals.1.symm)
    (le_of_eq sieve70_integer_totals.2.1) (by norm_num) hx hy

end BrunTitchmarsh
