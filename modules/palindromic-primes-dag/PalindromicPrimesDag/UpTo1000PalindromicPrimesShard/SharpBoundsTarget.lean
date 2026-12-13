import PalindromicPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace PalindromicPrimesDag.UpTo1000PalindromicPrimesShard


theorem le1000_palindromic_primes_ok : PalindromicPrimesDag.Specs.UpTo1000PalindromicPrimesShardSpec := by
  intro N hN
  refine ⟨10301, by omega, le_rfl, ?_, ?_⟩
  · norm_num
  · rfl

end PalindromicPrimesDag.UpTo1000PalindromicPrimesShard
