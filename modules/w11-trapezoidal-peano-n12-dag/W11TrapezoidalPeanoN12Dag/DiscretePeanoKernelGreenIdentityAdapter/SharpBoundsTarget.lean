import W11TrapezoidalPeanoN12Dag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11TrapezoidalPeanoN12Dag.DiscretePeanoKernelGreenIdentityAdapter


theorem peano_green_id_ok : W11TrapezoidalPeanoN12Dag.Specs.DiscretePeanoKernelGreenIdentityAdapterSpec := by
  intro f hzero hend
  norm_num [Finset.sum_range_succ, hzero, hend]
  ring

end W11TrapezoidalPeanoN12Dag.DiscretePeanoKernelGreenIdentityAdapter
