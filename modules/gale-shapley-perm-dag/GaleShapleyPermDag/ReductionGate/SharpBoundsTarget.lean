import GaleShapleyPermDag.Specs

namespace GaleShapleyPermDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro adapter small large n p r hp hr
  by_cases hn : n ≤ 1
  · exact small n p r hn
  · obtain ⟨f, hf, hs⟩ := large n p r (by omega) hp hr
    exact adapter n p r f hf hs

#print axioms reduction_gate_ok
end GaleShapleyPermDag.ReductionGate
