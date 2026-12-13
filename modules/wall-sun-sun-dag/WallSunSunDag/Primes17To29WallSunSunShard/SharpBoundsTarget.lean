import WallSunSunDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WallSunSunDag.Primes17To29WallSunSunShard


theorem wss_primes_17_to_29_ok : WallSunSunDag.Specs.Primes17To29WallSunSunShardSpec := by
  intro p hp hlo hhi
  interval_cases p <;> norm_num at hp
  all_goals decide

end WallSunSunDag.Primes17To29WallSunSunShard
