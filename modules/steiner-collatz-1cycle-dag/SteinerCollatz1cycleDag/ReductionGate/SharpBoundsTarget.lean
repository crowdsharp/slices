import SteinerCollatz1cycleDag.Specs

open scoped Classical

namespace SteinerCollatz1cycleDag.ReductionGate


theorem reduction_gate_ok : SteinerCollatz1cycleDag.Specs.ReductionGateSpec := by
  intro _ squeeze eliminate k m hk hm hlarge hdiv
  have h1 : k = 1 := by
    by_contra hne
    exact (eliminate k m (by omega) hm hlarge) hdiv
  exact ⟨h1, (squeeze k m hk hm hlarge hdiv).2 h1⟩

end SteinerCollatz1cycleDag.ReductionGate
