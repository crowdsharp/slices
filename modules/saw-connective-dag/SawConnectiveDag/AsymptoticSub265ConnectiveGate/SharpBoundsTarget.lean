import SawConnectiveDag.Specs

open scoped Classical

namespace SawConnectiveDag.AsymptoticSub265ConnectiveGate


theorem saw_sub265_gate_ok : SawConnectiveDag.Specs.AsymptoticSub265ConnectiveGateSpec := by
  intro _ hbound
  obtain ⟨N, _, hN⟩ := hbound
  exact ⟨N, hN⟩

end SawConnectiveDag.AsymptoticSub265ConnectiveGate
