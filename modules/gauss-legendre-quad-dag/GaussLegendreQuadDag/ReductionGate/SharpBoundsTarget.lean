import GaussLegendreQuadDag.Specs

open scoped Classical

namespace GaussLegendreQuadDag.ReductionGate


theorem reduction_gate_ok : GaussLegendreQuadDag.Specs.ReductionGateSpec := by
  intro exactness positive n hn Pn x w hmon hdeg hnodes hroot horth hlow
  have h := exactness n hn Pn x w hmon hdeg hroot horth hlow
  exact ⟨h, fun i => positive n hn x w i hnodes h⟩

end GaussLegendreQuadDag.ReductionGate
