import SiegelRegularPrimesDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SiegelRegularPrimesDag.Primes7And11And13RegularShard

open SiegelRegularPrimesDag.Specs

theorem p7_11_13_kummer_regular_ok : SiegelRegularPrimesDag.Specs.Primes7And11And13RegularShardSpec := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro k hk hle
    have hmax : k ≤ 2 := by omega
    have hs : Finset.Ico 1 7 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
    rw [hs]
    interval_cases k <;> decide
  · refine ⟨by norm_num, by decide, ?_⟩
    intro k hk hle
    have hmax : k ≤ 4 := by omega
    have hs : Finset.Ico 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
    rw [hs]
    interval_cases k <;> decide
  · refine ⟨by norm_num, by decide, ?_⟩
    intro k hk hle
    have hmax : k ≤ 5 := by omega
    have hs : Finset.Ico 1 13 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by decide
    rw [hs]
    interval_cases k <;> decide

end SiegelRegularPrimesDag.Primes7And11And13RegularShard
