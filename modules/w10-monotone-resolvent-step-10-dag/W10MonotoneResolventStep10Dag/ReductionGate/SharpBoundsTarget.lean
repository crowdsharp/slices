import W10MonotoneResolventStep10Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10MonotoneResolventStep10Dag.ReductionGate


theorem reduction_gate_ok : W10MonotoneResolventStep10Dag.Specs.ReductionGateSpec := by
  intro hid hs hdiv d a b h
  apply hdiv
  apply sub_nonneg.mp
  rw [hid d a b]
  exact add_nonneg (hs d a b) (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

end W10MonotoneResolventStep10Dag.ReductionGate
