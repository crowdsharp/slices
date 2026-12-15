import RieselMinimumDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace RieselMinimumDag.SmallOddMultipliersUpTo19RieselShard


theorem odd_k_le19_riesel_ok : RieselMinimumDag.Specs.SmallOddMultipliersUpTo19RieselShardSpec := by
  intro k hk hk1 hk19
  interval_cases k <;> norm_num at hk
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

end RieselMinimumDag.SmallOddMultipliersUpTo19RieselShard
