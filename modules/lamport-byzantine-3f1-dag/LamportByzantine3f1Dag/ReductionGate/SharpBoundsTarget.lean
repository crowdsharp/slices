import LamportByzantine3f1Dag.Specs

open scoped Classical

namespace LamportByzantine3f1Dag.ReductionGate


theorem reduction_gate_ok : LamportByzantine3f1Dag.Specs.ReductionGateSpec := by
  intro quorum hexagon
  exact ⟨quorum,hexagon⟩

end LamportByzantine3f1Dag.ReductionGate
