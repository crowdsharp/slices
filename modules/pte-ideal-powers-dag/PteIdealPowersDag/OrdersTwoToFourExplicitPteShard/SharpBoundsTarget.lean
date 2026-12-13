import PteIdealPowersDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PteIdealPowersDag.OrdersTwoToFourExplicitPteShard


theorem orders_234_pte_ok : PteIdealPowersDag.Specs.OrdersTwoToFourExplicitPteShardSpec := by
  intro n hn h4
  interval_cases n
  · refine ⟨![0, 2], ![1, 1], by decide, ?_⟩
    intro k hk hkn
    interval_cases k
    decide
  · refine ⟨![0, 4, 5], ![1, 2, 6], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 4, 7, 11], ![1, 2, 9, 10], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide

end PteIdealPowersDag.OrdersTwoToFourExplicitPteShard
