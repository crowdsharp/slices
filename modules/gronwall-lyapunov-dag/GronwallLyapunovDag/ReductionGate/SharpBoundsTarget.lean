import GronwallLyapunovDag.Specs

open scoped Classical

namespace GronwallLyapunovDag.ReductionGate


theorem reduction_gate_ok : GronwallLyapunovDag.Specs.ReductionGateSpec := by
  intro gronwall lyapunov
  exact ⟨gronwall, lyapunov⟩

end GronwallLyapunovDag.ReductionGate
