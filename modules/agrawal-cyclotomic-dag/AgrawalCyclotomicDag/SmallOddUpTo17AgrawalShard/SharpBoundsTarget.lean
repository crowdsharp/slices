import AgrawalCyclotomicDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace AgrawalCyclotomicDag.SmallOddUpTo17AgrawalShard


theorem odd_le17_agrawal_ok : AgrawalCyclotomicDag.Specs.SmallOddUpTo17AgrawalShardSpec := by
  have bad9_7 : ¬ AgrawalCyclotomicDag.Specs.agrawalCongruence 9 7 := by
    intro hc
    have he := hc 3 (by decide)
    revert he
    decide
  have bad15_11 : ¬ AgrawalCyclotomicDag.Specs.agrawalCongruence 15 11 := by
    intro hc
    have he := hc 1 (by decide)
    revert he
    decide
  have bad15_13 : ¬ AgrawalCyclotomicDag.Specs.agrawalCongruence 15 13 := by
    intro hc
    have he := hc 3 (by decide)
    revert he
    decide
  intro n r hn hbound hodd h2 hr hcop hdiv hcong
  interval_cases n <;> norm_num at hodd <;> norm_num
  all_goals interval_cases r <;> norm_num [Nat.coprime_iff_gcd_eq_one] at hcop <;> norm_num at hdiv
  all_goals first | exact (bad9_7 hcong).elim | exact (bad15_11 hcong).elim | exact (bad15_13 hcong).elim

end AgrawalCyclotomicDag.SmallOddUpTo17AgrawalShard
