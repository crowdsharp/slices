import MersenneInfinitudeDag.Specs
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace MersenneInfinitudeDag.MersennePrimePrefixShard19


theorem mersenne_prefix_19_ok : MersenneInfinitudeDag.Specs.MersennePrimePrefixShard19Spec := by
  intro N hN
  refine ⟨19,hN,by norm_num,?_⟩
  have H : LucasLehmerTest 19 := rfl
  exact lucas_lehmer_sufficiency 19 (by decide) H

end MersenneInfinitudeDag.MersennePrimePrefixShard19
