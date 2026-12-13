import WilsonPrimesDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WilsonPrimesDag.NonWilsonSmallPrimesUpTo23Shard


theorem non_wilson_le23_only_5_13_ok : WilsonPrimesDag.Specs.NonWilsonSmallPrimesUpTo23ShardSpec := by
  intro p hp hW
  interval_cases p
  all_goals first | (left; rfl) | (right; rfl) |
    norm_num [Specs.isWilsonPrime, Nat.factorial] at hW

end WilsonPrimesDag.NonWilsonSmallPrimesUpTo23Shard
