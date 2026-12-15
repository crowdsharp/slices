import GaleShapleyMatchingDag.Specs

open scoped Classical

namespace GaleShapleyMatchingDag.ReductionGate


theorem reduction_gate_ok : GaleShapleyMatchingDag.Specs.ReductionGateSpec := by
  intro small multi n P R hP hR
  by_cases h : n ≤ 1
  · exact small n P R h
  · exact multi n P R (by omega) hP hR

end GaleShapleyMatchingDag.ReductionGate
