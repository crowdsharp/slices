import WolstenholmePrimesDag.Specs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WolstenholmePrimesDag.WolstenholmeCubicCongruenceShard


theorem wolstenholme_cubic_le17_ok : WolstenholmePrimesDag.Specs.WolstenholmeCubicCongruenceShardSpec := by

  refine ⟨by decide, ?_⟩
  intro p hp hlo hhi
  rw [Nat.choose_eq_descFactorial_div_factorial]
  interval_cases p <;> first | exact ((by decide : ¬ _) hp).elim | decide +kernel


end WolstenholmePrimesDag.WolstenholmeCubicCongruenceShard
