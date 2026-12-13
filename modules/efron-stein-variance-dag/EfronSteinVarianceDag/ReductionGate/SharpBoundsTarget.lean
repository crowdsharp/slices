import EfronSteinVarianceDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace EfronSteinVarianceDag.ReductionGate


theorem reduction_gate_ok : EfronSteinVarianceDag.Specs.ReductionGateSpec := by
  intro variance coord n f c hnon hcap
  exact (variance n f).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => coord n f c hnon hcap i)
    (div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le 4)))

end EfronSteinVarianceDag.ReductionGate
