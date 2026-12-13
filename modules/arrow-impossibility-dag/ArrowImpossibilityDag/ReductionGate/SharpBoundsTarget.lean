import ArrowImpossibilityDag.Specs

open scoped Classical

namespace ArrowImpossibilityDag.ReductionGate


theorem reduction_gate_ok : ArrowImpossibilityDag.Specs.ReductionGateSpec := by
  intro single multi n m F hn hm hpareto hiia
  by_cases h : n = 1
  · exact single n m F h hm hpareto
  · exact multi n m F (by omega) hm hpareto hiia

end ArrowImpossibilityDag.ReductionGate
