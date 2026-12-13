import Lychrel196OrbitDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace Lychrel196OrbitDag.FirstThirtySteps196NonPalindromeShard


theorem first_30_lychrel196_ok : Lychrel196OrbitDag.Specs.FirstThirtySteps196NonPalindromeShardSpec := by
  intro k hk
  unfold Lychrel196OrbitDag.Specs.IsPalindrome10
  interval_cases k <;> decide

end Lychrel196OrbitDag.FirstThirtySteps196NonPalindromeShard
