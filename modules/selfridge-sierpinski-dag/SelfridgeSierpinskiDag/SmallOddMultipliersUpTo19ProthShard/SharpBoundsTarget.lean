import SelfridgeSierpinskiDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SelfridgeSierpinskiDag.SmallOddMultipliersUpTo19ProthShard


theorem odd_k_le19_proth_ok : SelfridgeSierpinskiDag.Specs.SmallOddMultipliersUpTo19ProthShardSpec := by
  intro k hk h19
  interval_cases k <;> norm_num at hk
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩

end SelfridgeSierpinskiDag.SmallOddMultipliersUpTo19ProthShard
