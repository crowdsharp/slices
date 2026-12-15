import ErdosDiscrepancyDag.Specs

open scoped Classical

namespace ErdosDiscrepancyDag.ReductionGate

theorem reduction_gate_ok : ErdosDiscrepancyDag.Specs.ReductionGateSpec := by
  intro reduction variance unbounded
  exact reduction (unbounded variance)

end ErdosDiscrepancyDag.ReductionGate
