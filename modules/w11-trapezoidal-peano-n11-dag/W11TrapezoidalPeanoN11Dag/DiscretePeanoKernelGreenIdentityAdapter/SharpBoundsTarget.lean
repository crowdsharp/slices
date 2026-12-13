import W11TrapezoidalPeanoN11Dag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11TrapezoidalPeanoN11Dag.DiscretePeanoKernelGreenIdentityAdapter


theorem peano_green_id_ok : W11TrapezoidalPeanoN11Dag.Specs.DiscretePeanoKernelGreenIdentityAdapterSpec := by
  intro f hzero hend
  norm_num [Finset.sum_range_succ, hzero, hend]
  ring

end W11TrapezoidalPeanoN11Dag.DiscretePeanoKernelGreenIdentityAdapter
