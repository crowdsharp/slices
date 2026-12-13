import WallSunSunDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WallSunSunDag.SmallPrimesUpTo13WallSunSunShard


theorem wss_primes_le13_ok : WallSunSunDag.Specs.SmallPrimesUpTo13WallSunSunShardSpec := by
  intro p hp h2 h5 hlo
  interval_cases p <;> norm_num at hp
  all_goals norm_num at h2
  all_goals norm_num at h5
  all_goals decide

end WallSunSunDag.SmallPrimesUpTo13WallSunSunShard
