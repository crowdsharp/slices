import PteIdealPowersDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PteIdealPowersDag.OrdersFiveToTenKnownPteShard


theorem orders_5_to_10_pte_ok : PteIdealPowersDag.Specs.OrdersFiveToTenKnownPteShardSpec := by
  intro n hlo hhi
  interval_cases n
  · refine ⟨![0, 9, 13, 26, 32], ![2, 4, 20, 21, 33], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 9, 17, 34, 36, 46], ![1, 6, 24, 25, 42, 44], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 14, 16, 45, 54, 73, 83], ![3, 5, 28, 34, 65, 66, 84], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 4, 9, 23, 27, 41, 46, 50], ![1, 2, 11, 20, 30, 39, 48, 49], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 24, 30, 83, 86, 133, 157, 181, 197], ![1, 17, 41, 65, 112, 115, 168, 174, 198], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide
  · refine ⟨![0, 12, 125, 213, 214, 412, 413, 501, 614, 626], ![5, 6, 133, 182, 242, 384, 444, 493, 620, 621], by decide, ?_⟩
    intro k hk hkn
    interval_cases k <;> decide

end PteIdealPowersDag.OrdersFiveToTenKnownPteShard
