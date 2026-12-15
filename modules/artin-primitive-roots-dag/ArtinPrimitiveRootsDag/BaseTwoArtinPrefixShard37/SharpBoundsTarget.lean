import ArtinPrimitiveRootsDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace ArtinPrimitiveRootsDag.BaseTwoArtinPrefixShard37


theorem base_two_artin_37_ok : ArtinPrimitiveRootsDag.Specs.BaseTwoArtinPrefixShard37Spec := by
  intro N hN
  refine ⟨37, hN, by norm_num, by norm_num, ?_⟩
  intro k hk
  have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  have hhi' : k ≤ 35 := hhi
  interval_cases k <;> norm_num

end ArtinPrimitiveRootsDag.BaseTwoArtinPrefixShard37
