import ThabitPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace ThabitPrimesDag.ThabitPrimePrefixShard18


theorem thabit_prefix_18_ok : ThabitPrimesDag.Specs.ThabitPrimePrefixShard18Spec := by
  intro N hN
  exact ⟨18,hN,by norm_num⟩

end ThabitPrimesDag.ThabitPrimePrefixShard18
