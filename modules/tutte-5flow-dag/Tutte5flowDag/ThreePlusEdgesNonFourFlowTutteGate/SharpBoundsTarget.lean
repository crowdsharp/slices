import Tutte5flowDag.Specs

open scoped Classical

namespace Tutte5flowDag.ThreePlusEdgesNonFourFlowTutteGate


theorem three_plus_tutte_5flow_gate_ok : Tutte5flowDag.Specs.ThreePlusEdgesNonFourFlowTutteGateSpec := by
  intro _ _ small tail n m u v hloop hcut
  by_cases h : m ≤ 2
  · exact small n m u v h hloop hcut
  · exact tail n m u v (by omega) hloop hcut

end Tutte5flowDag.ThreePlusEdgesNonFourFlowTutteGate
