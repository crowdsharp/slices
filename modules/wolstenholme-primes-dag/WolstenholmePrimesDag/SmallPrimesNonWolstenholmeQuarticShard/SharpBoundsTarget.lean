import WolstenholmePrimesDag.Specs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WolstenholmePrimesDag.SmallPrimesNonWolstenholmeQuarticShard


theorem non_wolstenholme_le19_ok : WolstenholmePrimesDag.Specs.SmallPrimesNonWolstenholmeQuarticShardSpec := by

  intro p hp hhi
  have hlo := hp.two_le
  rw [Nat.choose_eq_descFactorial_div_factorial]
  interval_cases p <;> first | exact ((by decide : ¬ _) hp).elim | decide +kernel


end WolstenholmePrimesDag.SmallPrimesNonWolstenholmeQuarticShard
