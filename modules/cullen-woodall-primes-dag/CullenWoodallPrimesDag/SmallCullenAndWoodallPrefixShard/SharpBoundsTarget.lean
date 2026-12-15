import CullenWoodallPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace CullenWoodallPrimesDag.SmallCullenAndWoodallPrefixShard


theorem small_cullen_woodall_shard_ok : CullenWoodallPrimesDag.Specs.SmallCullenAndWoodallPrefixShardSpec := by
  constructor
  · intro N hN
    exact ⟨1, hN, by norm_num⟩
  · intro N hN
    exact ⟨6, hN, by norm_num⟩

end CullenWoodallPrimesDag.SmallCullenAndWoodallPrefixShard
