import AgohGiugaPrimalityDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.BigOperators

open scoped Classical

namespace AgohGiugaPrimalityDag.SmallRangeUpTo35AgohGiugaShard


theorem n_le35_agoh_giuga_ok : AgohGiugaPrimalityDag.Specs.SmallRangeUpTo35AgohGiugaShardSpec := by
  intro n hn h35
  interval_cases n <;> norm_num [Specs.strongGiugaSumMod,Nat.Icc_eq_range'] <;> decide

end AgohGiugaPrimalityDag.SmallRangeUpTo35AgohGiugaShard
